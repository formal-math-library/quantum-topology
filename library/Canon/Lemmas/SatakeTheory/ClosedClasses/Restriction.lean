import Canon.Lemmas.SatakeTheory.FundamentalClassCup
import Canon.Lemmas.SatakeTheory.PinningPart2.CupRestriction

/-!
# Restriction of classes to a smaller closed subset

For closed subsets `Z ⊆ Z'` of a smooth proper variety a class of `Z'` restricts to a class of `Z`.
Restriction is linear and functorial, the restriction from `Z` to itself is the identity, and the
cup product by the restriction of a class is the cup product by the class followed by the
restriction of compactly supported cohomology. No other class of `Z` has these cup products.

## Main definitions

* `SatakeTheory.closedRestriction`: the map `H^a(Z') ⟶ H^a(Z)`.
* `SatakeTheory.compactRestriction`: the map `H_c^j(Z', -) ⟶ H_c^j(Z, -)`.

## Main results

* `SatakeTheory.closedRestriction_self`, `SatakeTheory.closedRestriction_closedRestriction`
* `SatakeTheory.closedCup_closedRestriction`, `SatakeTheory.Paired.IsCupProduct.closedRestriction`
* `SatakeTheory.isCupProduct_closedRestriction_iff`: on modules that live on `Z`.
* `SatakeTheory.eq_closedRestriction_iff`: the cup products determine the restriction.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

section Support

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {Z Z' : Set T}

/-- The map from the extension by zero from a closed subset to that from a smaller one. -/
def closedSupportMap (hZ : IsClosed Z) (hZ' : IsClosed Z') (hsub : Z ⊆ Z') :
    extendByZero (R := R) hZ'.isLocallyClosed ⟶ extendByZero hZ.isLocallyClosed :=
  extendByZeroTrans _ _ (by rw [coborder_eq_univ_iff.2 hZ', coborder_eq_univ_iff.2 hZ])
    (closure_mono hsub)

/-- It is the canonical map. -/
theorem isCanonical_closedSupportMap (hZ : IsClosed Z) (hZ' : IsClosed Z') (hsub : Z ⊆ Z')
    (M : SheafOfModules.{u} R) : IsCanonical ((closedSupportMap hZ hZ' hsub).app M) :=
  isCanonical_extendByZeroTrans _ _

end Support

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Z Z' Z'' : Set X.left}
  (hZ : IsClosed Z) (hZ' : IsClosed Z') (hsub : Z ⊆ Z')

/-- Restriction `H^a(Z') ⟶ H^a(Z)` of classes to a smaller closed subset. -/
def closedRestriction (a : ℕ) : Paired.closedCohomology X hZ' a →ₗ[k]
    Paired.closedCohomology X hZ a :=
  LinearMap.piMap fun n => ((SupportDual.equivariantMap (k := k)
    (R := differentialOperatorSheaf X) (structureModuleOfDim X n) (closedSupportMap hZ hZ' hsub) n
      ((a : ℤ) - n)).app (structureModuleOfDim X n)).hom

/-- The values of a restricted class. -/
theorem closedRestriction_apply {a : ℕ} (x : Paired.closedCohomology X hZ' a) (n : ℕ)
    (b : IntExt ((extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) ((n : ℤ) - ((a : ℤ) - n))) :
    (closedRestriction hZ hZ' hsub a x n).1 b =
      (x n).1 (IntExt.precomp (k := k) ((closedSupportMap hZ hZ' hsub).app _) _ _ b) :=
  rfl

/-- Restriction to the closed subset itself is the identity. -/
theorem closedRestriction_self {a : ℕ} (x : Paired.closedCohomology X hZ a) :
    closedRestriction hZ hZ subset_rfl a x = x :=
  funext fun n => Subtype.ext (LinearMap.ext fun b => by
    rw [closedRestriction_apply,
      (isCanonical_closedSupportMap hZ hZ subset_rfl (structureModuleOfDim X n)).eq isCanonical_id,
      IntExt.precomp_id])

/-- Restriction in two steps is restriction. -/
theorem closedRestriction_closedRestriction (hZ'' : IsClosed Z'') (hsub' : Z' ⊆ Z'') {a : ℕ}
    (x : Paired.closedCohomology X hZ'' a) :
    closedRestriction hZ hZ' hsub a (closedRestriction hZ' hZ'' hsub' a x) =
      closedRestriction hZ hZ'' (hsub.trans hsub') a x :=
  funext fun n => Subtype.ext (LinearMap.ext fun b => by
    rw [closedRestriction_apply, closedRestriction_apply, closedRestriction_apply,
      ← IntExt.precomp_comp,
      ((isCanonical_closedSupportMap hZ' hZ'' hsub' (structureModuleOfDim X n)).comp
        (isCanonical_closedSupportMap hZ hZ' hsub (structureModuleOfDim X n))
          (Set.inter_subset_right.trans hsub)).eq
            (isCanonical_closedSupportMap hZ hZ'' (hsub.trans hsub') (structureModuleOfDim X n))])

variable [CharZero k] [Smooth X.hom] [IsProper X.hom]

/-- Restriction `H_c^j(Z', -) ⟶ H_c^j(Z, -)` to a smaller closed subset. -/
def compactRestriction (j : ℤ) :
    compactDeRham X hZ'.isLocallyClosed j ⟶ compactDeRham X hZ.isLocallyClosed j :=
  moduleProductMap fun n => SupportDual.equivariantMap (k := k)
    (R := differentialOperatorSheaf X) (structureModuleOfDim X n) (closedSupportMap hZ hZ' hsub) n j

/-- Restriction to a closed subset in two steps is restriction. -/
theorem deRhamRestriction_comp_compactRestriction (e : ℤ) :
    deRhamRestriction X hZ' e ≫ compactRestriction hZ hZ' hsub e = deRhamRestriction X hZ e := by
  refine NatTrans.ext (funext fun M => ModuleCat.hom_ext (LinearMap.ext fun h => funext fun n =>
    Subtype.ext (LinearMap.ext fun b => ?_)))
  refine congrArg (IntExt.comp (k := k) (structureModuleOfDim X n) M _ _ (2 * n)
    (by push_cast; ring) (h n)) ?_
  exact (IntExt.precomp_comp (k := k) _ _ _ _ b).symm.trans (congrArg
    (fun f => IntExt.precomp (k := k) f (structureModuleOfDim X n) ((n : ℤ) - e) b)
    ((isCanonical_closedSupportMap hZ hZ' hsub M).restrictToClosed_comp hZ' hZ hsub))

/-- **Cup product by the restriction of a class** is cup product by the class followed by
restriction. -/
theorem closedCup_closedRestriction {a : ℕ} (x : Paired.closedCohomology X hZ' a) (e : ℤ) :
    Paired.closedCup (closedRestriction hZ hZ' hsub a x) e =
      Paired.closedCup x e ≫ compactRestriction hZ hZ' hsub (e + a) := by
  obtain ⟨_, _⟩ := exact_extendByZero X hZ
  obtain ⟨_, _⟩ := exact_extendByZero X hZ'
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  refine NatTrans.ext (funext fun M => ModuleCat.hom_ext (LinearMap.ext fun h => funext fun n =>
    Subtype.ext (LinearMap.ext fun b => ?_)))
  exact congrArg (x n).1 (intComp_intMap_precomp (k := k) (closedSupportMap hZ hZ' hsub)
    (structureModuleOfDim X n) M (structureModuleOfDim X n) _ _ _ (by omega) (h n) b).symm

/-- So cup products with a class are cup products with its restriction. -/
theorem Paired.IsCupProduct.closedRestriction {a : ℕ} {x : Paired.closedCohomology X hZ' a} {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {h : (pointPushforward X e).obj M}
    {h' : (pointPushforward X (e + a)).obj M} (hh : Paired.IsCupProduct x h h') :
    Paired.IsCupProduct (closedRestriction hZ hZ' hsub a x) h h' := by
  have h₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (deRhamRestriction_comp_compactRestriction hZ hZ' hsub (e + a)) M) h'
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (closedCup_closedRestriction hZ hZ' hsub x e) M) h
  exact h₁.symm.trans ((congrArg ((compactRestriction hZ hZ' hsub (e + a)).app M).hom hh).trans
    h₂.symm)

/-- Nothing is lost in the restriction of compactly supported cohomology of a module that is zero
off the smaller subset. -/
theorem injective_compactRestriction {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : ∀ z, z ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) z).obj M))
    (j : ℤ) : Function.Injective ((compactRestriction hZ hZ' hsub j).app M).hom := by
  have := isIso_app_of_isCanonical hsub hM (isCanonical_closedSupportMap hZ hZ' hsub M)
  intro φ ψ h
  refine funext fun n => Subtype.ext (LinearMap.ext fun b => ?_)
  have hb : IntExt.precomp (k := k) ((closedSupportMap hZ hZ' hsub).app M) _ _
      (IntExt.precomp (k := k) (inv ((closedSupportMap hZ hZ' hsub).app M)) _ _ b) = b := by
    rw [← IntExt.precomp_comp, IsIso.hom_inv_id, IntExt.precomp_id]
  have key := congrArg (fun f => (f n).1
    (IntExt.precomp (k := k) (inv ((closedSupportMap hZ hZ' hsub).app M)) _ _ b)) h
  exact (congrArg (φ n).1 hb).symm.trans (key.trans (congrArg (ψ n).1 hb))

/-- **On a module that is zero off the smaller subset** a class and its restriction have the same
cup products. -/
theorem isCupProduct_closedRestriction_iff {a : ℕ} {x : Paired.closedCohomology X hZ' a} {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : ∀ z, z ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) z).obj M))
    {h : (pointPushforward X e).obj M} {h' : (pointPushforward X (e + a)).obj M} :
    Paired.IsCupProduct (closedRestriction hZ hZ' hsub a x) h h' ↔ Paired.IsCupProduct x h h' := by
  refine ⟨fun hh => injective_compactRestriction hZ hZ' hsub hM (e + a) ?_,
    Paired.IsCupProduct.closedRestriction hZ hZ' hsub⟩
  have h₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (deRhamRestriction_comp_compactRestriction hZ hZ' hsub (e + a)) M) h'
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (closedCup_closedRestriction hZ hZ' hsub x e) M) h
  exact h₁.trans (hh.trans h₂)

/-- A class is determined by its cup products. -/
theorem eq_of_closedCup_eq {a : ℕ}
    {x y : Paired.closedCohomology X hZ a}
        (h : ∀ e, Paired.closedCup x e = Paired.closedCup y e) : x = y := by
  classical
  refine funext fun n => Subtype.ext (LinearMap.ext fun b => ?_)
  let F : ℕ → Type u := fun p =>
    IntExt (structureModuleOfDim X p) (structureModuleOfDim X n) ((p : ℤ) + -(n : ℤ))
  let one : F n := fun m => (show 0 = m.1 by have := m.2; omega) ▸ Ext.mk₀ (𝟙 _)
  let b' : IntExt ((extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) ((n : ℤ) - (-(n : ℤ) + a)) :=
    fun m => b ⟨m.1, by have := m.2; omega⟩
  have hh : (Pi.single n one : ∀ p, F p) n ⟨0, by omega⟩ = Ext.mk₀ (𝟙 _) :=
    congrFun (Pi.single_eq_same (M := F) n one) _
  have key := congrArg (fun f => (f n).1 b') (ConcreteCategory.congr_hom
    (NatTrans.congr_app (h (-(n : ℤ))) (structureModuleOfDim X n)) (Pi.single n one : ∀ p, F p))
  exact (closedCupPart_fundamental x n _ hh b').symm.trans
    (key.trans (closedCupPart_fundamental y n _ hh b'))

/-- **The restriction of a class is the only class** whose cup products are those of the class
followed by restriction. -/
theorem eq_closedRestriction_iff {a : ℕ} {x : Paired.closedCohomology X hZ' a}
    {y : Paired.closedCohomology X hZ a} :
    y = closedRestriction hZ hZ' hsub a x ↔
      ∀ e, Paired.closedCup y e = Paired.closedCup x e ≫ compactRestriction hZ hZ' hsub (e + a) :=
  ⟨fun h e => h ▸ closedCup_closedRestriction hZ hZ' hsub x e, fun h => eq_of_closedCup_eq hZ
    fun e => (h e).trans (closedCup_closedRestriction hZ hZ' hsub x e).symm⟩

end SatakeTheory

end
