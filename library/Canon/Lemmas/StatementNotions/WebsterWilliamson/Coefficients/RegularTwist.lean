import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ScalarExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseTwists
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Hypercohomology
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-!
# The regular sheaf and twists

A twist by a unit changes the regular sheaf only up to isomorphism. So the extensions of the regular
sheaf by the twists of a sheaf are the same, up to the action of the Frobenius automorphism.

## Main definitions

* `WebsterWilliamson.regularTwist`: the regular sheaf is isomorphic to its twists.
* `WebsterWilliamson.constantTwist`: the twists of the constant sheaves.

## Main results

* `WebsterWilliamson.exists_ext_constantSheaf_equiv`: the extensions of the regular sheaf by the
  twists of a constant sheaf.
-/

open CategoryTheory Abelian

universe w v u

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

/-- An equivalence that changes an object only up to isomorphism changes the extensions of this
object only up to isomorphism. -/
theorem exists_ext_equiv {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]
    [HasExt.{w} A] {R : Type*} [CommRing R] [Linear R A] (W : A ⥤ A) [W.Additive] [W.Linear R]
    [W.IsEquivalence] {G X Y : A} (i : G ≅ W.obj G) {f : G ⟶ G} {u : R}
    (h : f ≫ i.hom = u • i.hom ≫ W.map f) (j : W.obj X ≅ Y) (n : ℕ) :
    ∃ e : Ext G X n ≃ₗ[R] Ext G Y n, ∀ x,
      (Ext.mk₀ f).comp (e x) (zero_add n) = u • e ((Ext.mk₀ f).comp x (zero_add n)) := by
  let e' : Ext (W.obj G) (W.obj X) n →ₗ[R] Ext G Y n :=
    (Ext.mk₀ i.hom).precompOfLinear R Y (zero_add n) ∘ₗ
      (Ext.mk₀ j.hom).postcompOfLinear R _ (add_zero n)
  have he : Function.Bijective e' := Function.bijective_iff_has_inverse.2
    ⟨(Ext.mk₀ i.inv).precompOfLinear R _ (zero_add n) ∘ₗ
      (Ext.mk₀ j.inv).postcompOfLinear R _ (add_zero n), fun x ↦ by simp [e'], fun x ↦ by simp [e']⟩
  refine ⟨.ofBijective (e' ∘ₗ W.mapExtLinearMap R G X n)
    (he.comp (W.mapExt_bijective_of_preservesInjectiveObjects G X n)), fun x ↦ ?_⟩
  have : (Ext.mk₀ (W.map f)).comp (x.mapExactFunctor W) (zero_add n) =
      ((Ext.mk₀ f).comp x (zero_add n)).mapExactFunctor W := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  suffices (Ext.mk₀ f).comp ((Ext.mk₀ i.hom).comp ((x.mapExactFunctor W).comp (Ext.mk₀ j.hom)
      (add_zero n)) (zero_add n)) (zero_add n) = u • (Ext.mk₀ i.hom).comp ((((Ext.mk₀ f).comp x
        (zero_add n)).mapExactFunctor W).comp (Ext.mk₀ j.hom) (add_zero n)) (zero_add n) from this
  rw [← this, Ext.mk₀_comp_mk₀_assoc, h, Ext.mk₀_smul, Ext.smul_comp,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc]

end StatementNotions.WebsterWilliamson.Edge

namespace WebsterWilliamson

open Charts QuotientStack StatementNotions.WebsterWilliamson Edge

variable {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)

/-- The multiplication of the coefficient of the `n`-th power of the Frobenius automorphism by the
`n`-th power of a unit. -/
def regularScaling : (ℤ →₀ ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] (ℤ →₀ ℤ_[ℓ]) :=
  Finsupp.basisSingleOne.equiv (Finsupp.basisSingleOne.unitsSMul (u ^ ·)) (.refl ℤ)

theorem regularScaling_single (n : ℤ) :
    regularScaling u (.single n 1) = (u ^ n).1 • .single n 1 := by
  refine (Finsupp.basisSingleOne.equiv_apply n _ (.refl ℤ)).trans ?_
  rw [Module.Basis.unitsSMul_apply]
  rfl

theorem regularScaling_regularAut_zpow (j : ℤ) (m : ℕᵒᵖ) (x : ℤ →₀ ℤ_[ℓ]) :
    regularScaling u ((regularAut ℓ ^ j).hom.app m x) =
      (u ^ j).1 • (regularAut ℓ ^ j).hom.app m (regularScaling u x) := by
  refine DFunLike.congr_fun (Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_ :
    (regularScaling u).toLinearMap ∘ₗ ((regularAut ℓ ^ j).hom.app m).hom =
      (u ^ j).1 • ((regularAut ℓ ^ j).hom.app m).hom ∘ₗ (regularScaling u).toLinearMap) x
  refine (congrArg (regularScaling u) (IsPoint.regularAut_zpow_single j n 1 m)).trans ?_
  refine (regularScaling_single u _).trans (Eq.symm ?_)
  refine (congrArg (fun y ↦ (u ^ j).1 • (regularAut ℓ ^ j).hom.app m y)
    (regularScaling_single u n)).trans ?_
  refine (congrArg ((u ^ j).1 • ·) ((map_smul ((regularAut ℓ ^ j).hom.app m).hom _ _).trans
    (congrArg _ (IsPoint.regularAut_zpow_single j n 1 m)))).trans ?_
  change (u ^ j).1 • (u ^ n).1 • Finsupp.single (n + j) (1 : ℤ_[ℓ]) = _
  rw [smul_smul, ← Units.val_mul, ← zpow_add, add_comm]

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- The regular sheaf is isomorphic to its twist by a unit. -/
def regularTwist : regularSheaf S F ℓ ≅ (unitTwist S F u).obj (regularSheaf S F ℓ) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun _ ↦ (LocallyConstant.congrRightₗ ℤ_[ℓ] (regularScaling u)).toModuleIso) fun _ ↦
      ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ LocallyConstant.ext fun _ ↦
        regularScaling_regularAut_zpow u _ _ _)

theorem regularEnd_comp_regularTwist :
    regularEnd F ℓ S ≫ (regularTwist u S F).hom =
      u.1 • (regularTwist u S F).hom ≫ (unitTwist S F u).map (regularEnd F ℓ S) := by
  have h (m : ℕᵒᵖ) (x : ℤ →₀ ℤ_[ℓ]) := regularScaling_regularAut_zpow u 1 m x
  simp_rw [zpow_one] at h
  exact ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun _ ↦ LocallyConstant.ext fun _ ↦ h _ _

variable {S}

/-- The twists of the locally constant functions, if the Frobenius automorphism acts by a unit. -/
def locallyConstantTwist {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) {u v w : Rˣ}
    (h : v * u = w) (Z : Set (SemiInvariant S)) :
    (unitTwist S F u).obj (locallyConstantSheaf F M (scalarAut M v) Z) ≅
      locallyConstantSheaf F M (scalarAut M w) Z :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun f ↦ (Category.comp_id _).trans
      (((h ▸ map_scalarAut_mul M u v Z f).symm).trans (Category.id_comp _).symm))

section Constant

variable [NeZero (ℓ : k)] (Z : Set (SemiInvariant S)) {a b c : ℤ} (h : a + b = c)

/-- The twist of a constant sheaf by a power of `q`. -/
def constantTwist :
    (unitTwist S F (twistUnit k ℓ b)).obj (constantSheaf F ℓ Z a) ≅ constantSheaf F ℓ Z c :=
  locallyConstantTwist F _ (by rw [← zpow_add, ← neg_add, h]) Z

include h

/-- The extensions of the regular sheaf by the twists of a constant sheaf are the same, up to the
action of the Frobenius automorphism. -/
theorem exists_ext_constantSheaf_equiv
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] (n : ℕ) :
    ∃ e : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
        (constantSheaf F ℓ Z a) n ≃ₗ[ℤ_[ℓ]]
      Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
        (constantSheaf F ℓ Z c) n, ∀ x,
      (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularEnd F ℓ S)).comp
          (e x) (zero_add n) = (twistUnit k ℓ b).1 •
        e ((Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularEnd F ℓ S)).comp
          x (zero_add n)) := by
  have : (unitTwist S F (twistUnit k ℓ b)).IsEquivalence :=
    (unitTwistEquivalence S F _).isEquivalence_functor
  have : (unitTwist S F (twistUnit k ℓ b)).Linear ℤ_[ℓ] := { }
  exact exists_ext_equiv (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (unitTwist S F _)
    (regularTwist _ S F) (regularEnd_comp_regularTwist _ S F) (constantTwist F Z h) n

end Constant

end WebsterWilliamson
