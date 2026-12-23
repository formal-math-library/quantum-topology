/-
The tilting modules of quantum `sl₂` given by matrices are those of the proofs as a ribbon category.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Links3.Proofs.QuantumSl2.TiltingModules
import Canon.Lemmas.TensorCat.BraidedFunctorGenerators
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Twist

/-!
# The ribbon category of tilting modules of quantum `sl₂`

At `q = s ^ 2` the official tilting modules given by matrices have the braiding of the R-matrix and
a twist.  The proofs use the tilting modules of Lusztig's quantum group with a ribbon structure of
the same kind.  The two ribbon categories are equivalent.  The negligible morphisms and the simple
Weyl modules correspond.

## Main results

* `Published3.Links.MatrixTilting.nonempty_toRankOne_iso`: the simple Weyl modules.
* `Published3.Links.MatrixTilting.toRankOne_map_twist`: the twists.
* `Published3.Links.MatrixTilting.isNegligible_toRankOne_iff`: the negligible morphisms.
* `Published3.Links.MatrixTilting.exists_ribbonEquivalence`: the ribbon categories.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open QuantumGroup QuantumGroup.CartanDatum QuantumSl2 Published3.QuantumSl2
open Canon.LusztigSpecialisation

namespace Published3.Links.MatrixTilting

variable {k : Type} [Field k] [CharZero k] [Algebra ℚ k] {ζ s : kˣ}

omit [Algebra ℚ k] in
/-- A module with a highest weight vector of weight `n` and the dimension `n + 1` is the simple Weyl
module. -/
theorem nonempty_iso_rankOneWeyl {n : ℕ} (hn : ∀ m < n, Canon.qNat ζ (m + 1) ≠ 0)
    (Y : Canon.FinDimModule k (RankOneAlgebra ζ)) {y : Y} (hy0 : y ≠ 0)
    (hy : y ∈ Canon.LusztigSpecialisation.weightSpace (Canon.CartanDatum.typeA 1) ζ Y
      fun _ => (n : ℤ))
    (hE : ∀ r, r ≠ 0 → Y.action (ofForm (Canon.CartanDatum.typeA 1) ζ
      (Canon.lusztigForm.dividedE (Canon.CartanDatum.typeA 1) 0 r)) y = 0)
    (hd : Module.finrank k Y = n + 1) : Nonempty (Y ≅ rankOneWeyl ζ n) := by
  obtain ⟨f, hf⟩ := exists_weylModuleHom_of_highest (D := Canon.CartanDatum.typeA 1) (ζ := ζ)
    (n := fun _ => n) hy fun i r hr => by
      rw [Subsingleton.elim i 0]
      exact hE r hr
  have hinj := injective_of_apply_rankOneTop_ne_zero hn f (hf.symm ▸ hy0)
  have hd' : Module.finrank k (rankOneWeyl ζ n) = Module.finrank k Y := by
    rw [hd, Module.finrank_eq_card_basis (rankOneBasis ζ n), Fintype.card_fin]
  let e : rankOneWeyl ζ n ≃ₗ[k] Y := LinearEquiv.ofBijective (f.restrictScalars k) ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd').1 hinj⟩
  exact ⟨(Canon.FinDimModule.isoMk (LinearEquiv.toFGModuleCatIso e) fun a =>
    LinearMap.ext fun x => f.map_smul a x).symm⟩

/-- A tilting module with `n + 1` basis vectors, one of them of the highest weight `n`, is the
simple Weyl module. -/
theorem nonempty_toRankOne_iso {ℓ n : ℕ} (hne : ∀ m, m + 1 < ℓ → Canon.qNat ζ (m + 1) ≠ 0)
    (hn : n < ℓ) (X : TiltingCat ζ) {i : X.obj.obj.ι} (hi : X.obj.obj.wt i = n)
    (hle : ∀ j, X.obj.obj.wt j ≤ n) (hc : Fintype.card X.obj.obj.ι = n + 1) :
    Nonempty ((toRankOne ζ).obj X ≅ weylTilting hne n hn) := by
  have hX := isLusztigAction_action X
  have hi' := hi ▸ hX.single_mem i
  have hE (r : ℕ) (hr : r ≠ 0) : action X (RestrictedUq.E _ k ζ 0 r) (Pi.single i 1) = 0 := by
    funext j
    by_contra h
    have h1 := hX.mem_weightSpace_iff.1 (RestrictedUq.E_apply_mem_weightSpace hi' r) j h
    have h2 := hle j
    omega
  obtain ⟨e⟩ := nonempty_iso_rankOneWeyl (n := n) (fun m hm => hne m (by omega))
    ((toRankOne ζ).obj X).obj (y := (Pi.single i 1 : X.obj.obj.ι → k))
    (fun h => one_ne_zero ((Pi.single_eq_same (M := fun _ => k) i 1).symm.trans (congrFun h i)))
    (weight_mem ((toRep ζ).obj X).obj hi') (fun r hr =>
      (LinearMap.congr_fun (action_E ((toRep ζ).obj X).obj r) _).trans (hE r hr))
    ((Module.finrank_fintype_fun_eq_card k).trans hc)
  exact ⟨ObjectProperty.isoMk _ e⟩

omit [CharZero k] [Algebra ℚ k] in
/-- The twist of the fundamental module is a scalar. -/
theorem twist_std : (TiltingCat.twist s).hom.app ⟨LusztigModule.std (s ^ 2), isTilting_std⟩ =
    (s : k) ^ 3 • 𝟙 (⟨LusztigModule.std (s ^ 2), isTilting_std⟩ : TiltingCat (s ^ 2)) :=
  ObjectProperty.hom_ext _ (LusztigModule.hom_ext
    (congrArg (fun f => f.hom) (FundamentalCat.twist_hom_app_fundamental s)))

/-- An additive functor that carries one automorphism of the identity to another on some objects
does so on the retracts of their finite direct sums. -/
theorem map_app_of_sum {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {X : C} {J : Type*} [Fintype J]
    {B : J → C} (i : ∀ j, X ⟶ B j) (p : ∀ j, B j ⟶ X) (h : ∑ j, i j ≫ p j = 𝟙 X)
    (hB : ∀ j, F.map (θ.hom.app (B j)) = θ'.hom.app (F.obj (B j))) :
    F.map (θ.hom.app X) = θ'.hom.app (F.obj X) := by
  have h1 (j : J) : F.map (θ.hom.app X) ≫ F.map (i j ≫ p j) =
      θ'.hom.app (F.obj X) ≫ F.map (i j ≫ p j) := by
    have e := congrArg F.map (θ.hom.naturality (i j))
    have e' := θ'.hom.naturality (F.map (i j))
    simp only [Functor.id_obj, Functor.id_map, Functor.map_comp] at e e'
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, ← e, ← e', hB]
  have h2 : 𝟙 (F.obj X) = ∑ j, F.map (i j ≫ p j) := by
    rw [← F.map_sum, h, CategoryTheory.Functor.map_id]
  refine (Category.comp_id _).symm.trans (Eq.trans ?_ (Category.comp_id _))
  exact (congrArg (F.map (θ.hom.app X) ≫ ·) h2).trans ((Preadditive.comp_sum _ _ _).trans
    ((Finset.sum_congr rfl fun j _ => h1 j).trans ((Preadditive.comp_sum _ _ _).symm.trans
      (congrArg (θ'.hom.app (F.obj X) ≫ ·) h2).symm)))

attribute [local instance] rankOneRightRigid

section Twist

variable [BraidedCategory (RankOneTilting (s ^ 2))] (hβ : IsRankOneBraiding (s ^ 2) s)

/-- The twists of the fundamental module agree. -/
theorem map_twist_std :
    letI := rMatrixRibbonOf rfl hβ
    (toRankOne (s ^ 2)).map
        ((TiltingCat.twist s).hom.app ⟨LusztigModule.std (s ^ 2), isTilting_std⟩) =
      (TensorCat.otherTwist (RankOneTilting (s ^ 2))).hom.app _ := by
  let := rMatrixRibbonOf rfl hβ
  have hne : ∀ m, m + 1 < 2 → Canon.qNat (s ^ 2) (m + 1) ≠ 0 := fun m hm => by
    obtain rfl : m = 0 := by omega
    simp [Canon.qNat_one]
  obtain ⟨e⟩ := nonempty_toRankOne_iso hne one_lt_two
    ⟨LusztigModule.std (s ^ 2), isTilting_std⟩ (i := (0 : Fin 2)) rfl (fun j : Fin 2 => by
      fin_cases j
      · exact le_rfl
      · exact (by decide : (-1 : ℤ) ≤ 1)) rfl
  have h := twist_weylTilting hne one_lt_two _
    (isInverseRibbonAction_rMatrixRibbonOf rfl hβ (weylTilting hne 1 one_lt_two))
  let V : TiltingCat (s ^ 2) := ⟨LusztigModule.std (s ^ 2), isTilting_std⟩
  have h1 : (toRankOne (s ^ 2)).map ((TiltingCat.twist s).hom.app V) = (s : k) ^ 3 • 𝟙 _ :=
    (congrArg (toRankOne (s ^ 2)).map twist_std).trans
      ((Functor.map_smul _ _ _).trans (congrArg _ (CategoryTheory.Functor.map_id _ V)))
  refine (cancel_mono e.hom).1 (Eq.trans ?_
    ((TensorCat.otherTwist (RankOneTilting (s ^ 2))).hom.naturality e.hom))
  refine (congrArg (· ≫ e.hom) h1).trans (Eq.trans ?_ (congrArg (e.hom ≫ ·) h).symm)
  rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id,
    Units.val_pow_eq_pow_val]
  rfl

/-- The twists of the tensor powers agree. -/
theorem map_twist_tensorPow (n : ℕ) :
    letI := rMatrixRibbonOf rfl hβ
    (toRankOne (s ^ 2)).map ((TiltingCat.twist s).hom.app ⟨_, isTilting_tensorPow (s ^ 2) n⟩) =
      (TensorCat.otherTwist (RankOneTilting (s ^ 2))).hom.app _ := by
  let := rMatrixRibbonOf rfl hβ
  have h := TiltingCat.isRibbon_twist (s := s)
  have h' := TensorCat.isRibbon_otherTwist (RankOneTilting (s ^ 2))
  induction n with
  | zero => exact TensorCat.map_twist_unit h.1 h'.1
  | succ n ih =>
    let V : TiltingCat (s ^ 2) := ⟨LusztigModule.std (s ^ 2), isTilting_std⟩
    let W : TiltingCat (s ^ 2) := ⟨_, isTilting_tensorPow (s ^ 2) n⟩
    have := TensorCat.map_twist_tensor (F := toRankOne (s ^ 2)) (X := V) (Y := W) h.1 h'.1
      (toRankOne_map_braiding hβ V W) (toRankOne_map_braiding hβ W V) (map_twist_std hβ) ih
    exact this

/-- **The twist.** The twists of tilting modules agree. -/
theorem toRankOne_map_twist (X : TiltingCat (s ^ 2)) :
    letI := rMatrixRibbonOf rfl hβ
    (toRankOne (s ^ 2)).map ((TiltingCat.twist s).hom.app X) =
      (Canon.RibbonCategory.twist ((toRankOne (s ^ 2)).obj X)).hom := by
  let := rMatrixRibbonOf rfl hβ
  obtain ⟨J, _, a, i, p, h⟩ := X.property
  exact map_app_of_sum (θ' := TensorCat.otherTwist (RankOneTilting (s ^ 2))) (toRankOne (s ^ 2))
    (B := fun j => ⟨_, isTilting_tensorPow (s ^ 2) (a j)⟩) (fun j => ObjectProperty.homMk (i j))
    (fun j => ObjectProperty.homMk (p j)) ((QuantumSl2.IsTilting (s ^ 2)).ι.map_injective
      ((Functor.map_sum _ _ _).trans h)) fun j => map_twist_tensorPow hβ (a j)

end Twist

section Negligible

attribute [local instance] rankOnePivotal

/-- The value of a closed morphism is the quantum value of its matrix. -/
theorem catTrace_toRankOne {X : TiltingCat ζ} (f : X ⟶ X) :
    ((Canon.catTrace ((toRankOne ζ).map f)).hom.hom.hom.hom (1 : k) : k) =
      WeightModuleB.qTrace f.hom.1 := by
  refine (FourthRoot.catTrace_apply _).trans ?_
  have hK : ((toRankOne ζ).obj X).obj.action (FourthRoot.kGen ζ) = X.obj.obj.K.toLin' := by
    refine Eq.trans ?_ (isLusztigAction_action X).K
    have := RestrictedUq.otherFunctor_obj_action (typeA 1) ζ ((toRep ζ).obj X).obj
      (RestrictedUq.K _ k ζ (Finsupp.single 0 1))
    rw [RestrictedUq.otherEquiv_K] at this
    exact this
  refine (congrArg
    (fun u => LinearMap.trace k (X.obj.obj.ι → k) (u * f.hom.1.1.toLin')) hK).trans ?_
  rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, Matrix.trace_mul_comm]
  rfl

/-- **Negligible morphisms** agree. -/
theorem isNegligible_toRankOne_iff {X Y : TiltingCat (s ^ 2)} (f : X ⟶ Y) :
    Canon.IsNegligible ((toRankOne (s ^ 2)).map f) ↔ f ∈ (tiltingNegligibleIdeal s).hom X Y := by
  have h (g : Y ⟶ X) : Canon.catTrace ((toRankOne (s ^ 2)).map g ≫ (toRankOne (s ^ 2)).map f) = 0 ↔
      WeightModuleB.qTrace (f ≫ g).hom.1 = 0 := by
    have e : WeightModuleB.qTrace (f ≫ g).hom.1 = WeightModuleB.qTrace (g ≫ f).hom.1 :=
      WeightModuleB.qTrace_comp_comm f.hom.1 g.hom.1
    rw [← Functor.map_comp, e, ← catTrace_toRankOne]
    exact ⟨fun h => by rw [h]; rfl, fun h => ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext
      (FGModuleCat.hom_ext (LinearMap.ext_ring h)))⟩
  refine ⟨fun hf g => (h g).1 (hf _), fun hf g => ?_⟩
  obtain ⟨g, rfl⟩ := (toRankOne (s ^ 2)).map_surjective g
  exact (h g).2 (hf g)

end Negligible

/-- **The ribbon category of tilting modules.** At a parameter with the square root `s` the official
tilting modules given by matrices are equivalent to those of the proofs as a linear ribbon category.
The negligible morphisms and the simple Weyl modules correspond. -/
theorem exists_ribbonEquivalence (hs : s ^ 2 = ζ) :
    letI := rankOneBraided hs
    letI := rMatrixRibbonOf hs (isRankOneBraiding_rankOneBraided hs)
    ∃ (F : TiltingCat (s ^ 2) ⥤ RankOneTilting ζ) (_ : F.Braided),
      (F.IsEquivalence ∧ F.Additive ∧ F.Linear k) ∧
      (∀ X, F.map ((TiltingCat.twist s).hom.app X) =
        (Canon.RibbonCategory.twist (F.obj X)).hom) ∧
      (∀ {X Y : TiltingCat (s ^ 2)} (f : X ⟶ Y),
        (letI := tiltingPivotal ζ; Canon.IsNegligible (F.map f)) ↔
          f ∈ (tiltingNegligibleIdeal s).hom X Y) ∧
      ∀ {ℓ n : ℕ} (hne : ∀ m, m + 1 < ℓ → Canon.qNat ζ (m + 1) ≠ 0) (hn : n < ℓ)
        (h : QuantumSl2.IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) n)),
        Nonempty (F.obj ⟨_, h⟩ ≅ weylTilting hne n hn) := by
  subst hs
  let := rankOneBraided (rfl : s ^ 2 = s ^ 2)
  have hβ := isRankOneBraiding_rankOneBraided (rfl : s ^ 2 = s ^ 2)
  let := rMatrixRibbonOf rfl hβ
  refine ⟨toRankOne (s ^ 2), ⟨toRankOne_map_braiding hβ⟩, ⟨{ }, inferInstance, inferInstance⟩,
    toRankOne_map_twist hβ, isNegligible_toRankOne_iff, fun {ℓ n} hne hn h => ?_⟩
  have hw (j : Fin (n + 1)) : (weylModule (s ^ 2) n).wt j = (n : ℤ) - 2 * ((j : ℕ) : ℤ) := rfl
  refine nonempty_toRankOne_iso hne hn _ (i := (0 : Fin (n + 1))) ((hw 0).trans (by simp))
    (fun j => (hw j).trans_le (by omega)) (Fintype.card_fin _)

end Published3.Links.MatrixTilting

end
