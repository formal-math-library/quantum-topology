import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalisationUnit

/-!
# Localisation at a function on stalks

On stalks `K ⟶ K[1/s]` inverts the germ of `s`. So its kernel is the `s`-torsion, localisation
kills only torsion modules, the unit is injective without torsion and the target of the cut of
such a module is torsion.

## Main results

* `LanglandsSatake.isLocalizedModule_stalk_localisationUnit`
* `LanglandsSatake.isZero_localisation_obj_iff`
* `LanglandsSatake.mono_localisationUnit`, `LanglandsSatake.isZero_localisation_cutTarget`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (s : Γ(X.left, ⊤)) (K : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left)

variable {K} in
/-- On stalks `K ⟶ K[1/s]` inverts the germ of `s`, the unit being given up to an equality. -/
theorem isLocalizedModule_stalk_of_heq {η : K ⟶ (localisation s).obj K}
    (hη : (localisationUnit s).app K ≍ η) :
    IsLocalizedModule (Submonoid.powers (cutGerm s x)) (stalkLinearMap η x) := by
  let A := X.left.presheaf.stalk x
  let S := Submonoid.powers (cutGerm s x)
  let ι : A →ₗ[A] StalkModule X (localFunctions s) x :=
    (stalkFunctionMap (localFunctionsUnit s) x) ∘ₗ (stalkStructureEquiv X x).toLinearMap
  have : IsLocalizedModule S ι := isLocalizedModule_stalk_localFunctions s x
  let eL := IsLocalizedModule.linearEquiv S (Algebra.linearMap A (Localization S)) ι
  let f := TensorProduct.mk A (Localization S) (StalkModule X K x) 1
  let e' : StalkModule X K x ⊗[A] StalkModule X (localFunctions s) x ≃ₗ[A]
      StalkModule X ((localisation s).obj K) x :=
    { tensorStalkEquiv K (localFunctions s) x with
      map_smul' := map_smul_tensorStalkEquiv K (localFunctions s) x }
  let e : Localization S ⊗[A] StalkModule X K x ≃ₗ[A]
      StalkModule X ((localisation s).obj K) x :=
    (TensorProduct.congr eL (LinearEquiv.refl A _)).trans ((TensorProduct.comm A _ _).trans e')
  have hm (m : StalkModule X K x) : (stalkAb (differentialOperatorSheaf X) x).map η m =
      tensorStalkEquiv K (localFunctions s) x (m ⊗ₜ ι 1) := by
    obtain rfl := eq_of_heq hη
    exact stalkAb_map_localisationUnit s x m
  have he : stalkLinearMap η x = e.toLinearMap ∘ₗ f :=
    LinearMap.ext fun m => by
      refine (hm m).trans ?_
      refine congrArg (fun q => e' (m ⊗ₜ q)) ?_
      exact (IsLocalizedModule.linearEquiv_apply S (Algebra.linearMap A (Localization S)) ι
        1).symm.trans (congrArg eL (map_one (algebraMap A (Localization S))))
  rw [he]
  exact IsLocalizedModule.of_linearEquiv S f e

/-- **On stalks `K ⟶ K[1/s]` inverts the germ of `s`.** -/
theorem isLocalizedModule_stalk_localisationUnit :
    IsLocalizedModule (Submonoid.powers (cutGerm s x))
      (stalkLinearMap ((localisationUnit s).app K) x) :=
  isLocalizedModule_stalk_of_heq (K := K) s x .rfl

variable {K}

/-- What dies in the localisation is killed by a power of the function. -/
theorem exists_pow_smul_eq_zero_of_localisationUnit {m : StalkModule X K x}
    (hm : stalkLinearMap ((localisationUnit s).app K) x m = 0) :
    ∃ n : ℕ, cutGerm s x ^ n • m = 0 := by
  have := isLocalizedModule_stalk_localisationUnit s K x
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (cutGerm s x)) _).1 hm
  exact ⟨n, hn⟩

/-- **Localisation kills exactly the torsion modules.** -/
theorem isZero_localisation_obj_iff :
    IsZero ((localisation s).obj K) ↔
      ∀ (x : X.left) (m : StalkModule X K x), ∃ n : ℕ, cutGerm s x ^ n • m = 0 := by
  refine ⟨fun h x m => exists_pow_smul_eq_zero_of_localisationUnit s x ?_,
    fun h => isZero_localisation s h⟩
  have := AddCommGrpCat.subsingleton_of_isZero
    ((stalkAb (differentialOperatorSheaf X) x).map_isZero h)
  exact this.elim _ _

omit [CharZero k] [Smooth X.hom] in
/-- A map that is injective on stalks is mono. -/
theorem mono_of_stalkLinearMap {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (η : M ⟶ N)
    (h : ∀ (x : X.left) (m : StalkModule X M x), stalkLinearMap η x m = 0 → m = 0) : Mono η := by
  refine Preadditive.mono_of_cancel_zero _ fun {P} g hg => hom_ext_stalkAb fun x =>
    ConcreteCategory.hom_ext _ _ fun z => ?_
  rw [Functor.map_zero]
  refine h x (stalkLinearMap g x z) ?_
  have := ConcreteCategory.congr_hom ((congrArg (stalkAb (differentialOperatorSheaf X) x).map
    hg).trans ((stalkAb (differentialOperatorSheaf X) x).map_zero _ _)) z
  rw [Functor.map_comp] at this
  exact this

/-- A module without torsion injects into its localisation. -/
theorem mono_localisationUnit (h : ∀ (x : X.left) (m : StalkModule X K x),
    cutGerm s x • m = 0 → m = 0) : Mono ((localisationUnit s).app K) := by
  refine mono_of_stalkLinearMap (M := K) _ fun x m hm => ?_
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_localisationUnit (K := K) s x hm
  induction n with
  | zero => rwa [pow_zero, one_smul] at hn
  | succ n ih => exact ih (h x _ (by rwa [pow_succ', mul_smul] at hn))

variable (K)

/-- **The cut is torsion**: localisation kills it. -/
theorem isZero_localisation_cutTarget [Mono ((localisationUnit s).app K)] :
    IsZero ((localisation s).obj ((cutTarget s).obj K)) := by
  refine isZero_localisation s fun x c => ?_
  have hS := (shortExact_cutSequence s (K := K)).map_of_exact
    (stalkAb (differentialOperatorSheaf X) x)
  obtain ⟨y, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).1 hS.epi_g c
  have := isLocalizedModule_stalk_localisationUnit s K x
  obtain ⟨⟨m, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalizedModule.surj (Submonoid.powers (cutGerm s x))
    (stalkLinearMap ((localisationUnit s).app K) x) y
  exact ⟨n, (map_smul (stalkLinearMap ((cutProjection s).app K) x) _ _).symm.trans
    ((congrArg (stalkLinearMap ((cutProjection s).app K) x) hy).trans
      (((ShortComplex.ab_exact_iff_function_exact _).1 hS.exact).apply_apply_eq_zero m))⟩

end SatakePackage.LanglandsSatake

end
