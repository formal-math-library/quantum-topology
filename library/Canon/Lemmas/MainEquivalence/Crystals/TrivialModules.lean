import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpaceCrystalsWeyl
import Canon.Lemmas.MainEquivalence.AffineImages.PrincipalOpen
import Canon.Lemmas.SatakeCategory.DifferentiallySimple
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple

/-!
# Modules over the operators that are trivial on a dense open set

Let `L` be a module over the differential operators of a smooth domain that is finite over the
functions. If it is isomorphic to the module of functions after a function other than zero is
inverted, it is so on the whole scheme.

## Main result

* `SatakeTheory.CoarseFunctor.Spencer.nonempty_functions_iso_of_away`
-/

universe u

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals SatakeCategory
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.Smooth k R] [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- **A module over the operators that is finite over the functions and trivial on a principal open
set is trivial.** -/
theorem nonempty_functions_iso_of_away {f : R} (hf : f ≠ 0) [IsLocalization.Away f S]
    {L : ModuleCat.{u} (differentialOperators k R)} [Module.Finite R L]
    (i : (inverseImage k R S).obj L ≅ functionsAsOperatorModule k S) :
    Nonempty (functionsAsOperatorModule k R ≅ L) := by
  have : Algebra.Etale R S := .of_isLocalizationAway f
  have hloc : IsLocalizedModule (Submonoid.powers f) (TensorProduct.mk R S L 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) S _).2
      (TensorProduct.isBaseChange R L S)
  have hS : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  let ext := extendOperator k R S
  have hmul (a : R) : ext (mulOperator a) = mulOperator (algebraMap R S a) :=
    extendOperator_eq fun r => (map_mul _ _ _).symm
  -- the module in the functions on the open set
  let φ : L →+ S := i.hom.hom.toAddMonoidHom.comp (toInverseImage S L)
  have hφ (P : differentialOperators k R) (m : L) : φ (P • m) = (ext P).1 (φ m) :=
    (congrArg i.hom.hom (toInverseImage_smul L P m)).trans (i.hom.hom.map_smul _ _)
  have hφ' (a : R) (m : L) : φ (a • m) = a • φ m := by
    rw [← mulOperator_smul, hφ, hmul, Algebra.smul_def]
    rfl
  have hsurj (x : S) : ∃ (n : ℕ) (m : L), f ^ n • x = φ m := by
    obtain ⟨⟨m, _, n, rfl⟩, h⟩ := hloc.surj (toTensor L (i.inv.hom x))
    have h' : (mulOperator (algebraMap R S (f ^ n)) : differentialOperators k S) • i.inv.hom x =
        toInverseImage S L m := (inducedAction_mulOperator L (mulOperator_smul L) _ _).trans
      ((algebraMap_smul S (f ^ n) (toTensor L (i.inv.hom x))).trans h)
    refine ⟨n, m, Eq.trans ?_ (congrArg i.hom.hom h')⟩
    rw [map_smul, Algebra.smul_def]
    exact congrArg (algebraMap R S (f ^ n) * ·) (ConcreteCategory.congr_hom i.inv_hom_id x).symm
  -- derivations act on both
  let D (δ : Derivation k R R) : differentialOperators k R := derivationOperator δ
  have hD (δ : Derivation k R R) (a : R) : D δ * mulOperator a = mulOperator (δ a) +
      mulOperator a * D δ := Subtype.ext (LinearMap.ext fun b => by
    refine (δ.leibniz a b).trans ((add_comm _ _).trans (congrArg (· + a * δ b) ?_))
    exact mul_comm b (δ a))
  have hsimple (I : Ideal R) (hI : I ≠ ⊥) (h : ∀ δ : Derivation k R R, ∀ a ∈ I, δ a ∈ I) :
      I = ⊤ := eq_top_of_derivation_mem I hI h
  let conn (δ : Derivation k R R) : L →+ L := DistribSMul.toAddMonoidHom L (D δ)
  have hconn (δ : Derivation k R R) (a : R) (m : L) :
      conn δ (a • m) = δ a • m + a • conn δ m := by
    change D δ • a • m = δ a • m + a • D δ • m
    rw [← mulOperator_smul, ← mul_smul, hD, add_smul, mul_smul, mulOperator_smul, mulOperator_smul]
  let conn' (δ : Derivation k R R) : S →+ S := ((ext (D δ)).1 : S →ₗ[k] S).toAddMonoidHom
  have hconn' (δ : Derivation k R R) (a : R) (s : S) :
      conn' δ (a • s) = δ a • s + a • conn' δ s := by
    have h := congrArg (fun P => (ext P).1 s) (hD δ a)
    simp only [map_mul, map_add, hmul] at h
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    exact h
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have := isTorsionFree_of_connection hsimple hconn
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun m hm => ?_
    have h : toInverseImage S L m = 0 := (i.toLinearEquiv.map_eq_zero_iff).1 hm
    obtain ⟨⟨_, n, rfl⟩, h⟩ := hloc.exists_of_eq (x₁ := m) (x₂ := 0) (h.trans (map_zero _).symm)
    rw [smul_zero] at h
    exact (smul_eq_zero_iff_right (pow_ne_zero n hf)).1 h
  -- the function one comes from the module
  let ψ : L →ₗ[R] S := { φ with map_smul' := hφ' }
  have hone (δ : Derivation k R R) : conn' δ 1 = 0 := by
    have h := extendOperator_algebraMap (S := S) (D δ) 1
    rw [map_one] at h
    exact h.trans ((congrArg (algebraMap R S) δ.map_one_eq_zero).trans (map_zero _))
  obtain ⟨t, ht⟩ : (1 : S) ∈ LinearMap.range ψ := by
    obtain ⟨n, m, h⟩ := hsurj 1
    refine mem_of_horizontal hsimple hconn' ?_ hone (pow_ne_zero n hf) ⟨m, h.symm⟩
    rintro δ _ ⟨m, rfl⟩
    exact ⟨D δ • m, hφ _ _⟩
  have htD (δ) : conn δ t = 0 :=
    hinj ((hφ (D δ) t).trans ((congrArg (ext (D δ)).1 ht).trans ((hone δ).trans (map_zero φ).symm)))
  have ht' (r : R) : φ (r • t) = algebraMap R S r := by
    rw [hφ', show φ t = 1 from ht, Algebra.algebraMap_eq_smul_one]
  have hgen : ∃ n : ℕ, ∀ m : L, f ^ n • m ∈ Submodule.span R {t} := by
    have h (m : L) : ∃ n : ℕ, f ^ n • m ∈ Submodule.span R {t} := by
      obtain ⟨⟨a, _, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) (φ m)
      refine ⟨n, Submodule.mem_span_singleton.2 ⟨a, hinj ?_⟩⟩
      rw [ht', hφ', Algebra.smul_def, mul_comm]
      exact h.symm
    obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := L)
    choose n hn using h
    refine ⟨∑ j, n (v j), fun m => ?_⟩
    have hle : ⊤ ≤ (Submodule.span R {t}).comap (LinearMap.lsmul R L (f ^ ∑ j, n (v j))) := by
      rw [← hv, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have e : f ^ ∑ j, n (v j) = f ^ (∑ j, n (v j) - n (v j)) * f ^ n (v j) := by
        rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (f := fun j => n (v j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))]
      change f ^ (∑ j, n (v j)) • v j ∈ Submodule.span R {t}
      rw [e, mul_smul]
      exact Submodule.smul_mem _ _ (hn (v j))
    exact hle Submodule.mem_top
  obtain ⟨n, hn⟩ := hgen
  have htop := span_eq_top_of_horizontal hsimple hconn (E := {t}) (by rintro _ rfl; exact htD)
    (pow_ne_zero n hf) hn
  let g : functionsAsOperatorModule k R →ₗ[differentialOperators k R] L :=
    { toFun := fun r : R => r • t
      map_add' := fun r s => add_smul (R := R) r s t
      map_smul' := fun P r => hinj ((ht' _).trans ((hφ P _).trans ((congrArg (ext P).1
        (ht' r)).trans (extendOperator_algebraMap P r))).symm) }
  refine ⟨(LinearEquiv.ofBijective g ⟨fun r s h => ?_, fun m => ?_⟩).toModuleIso⟩
  · exact hS ((ht' r).symm.trans ((congrArg φ h).trans (ht' s)))
  · exact Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top)

end SatakeTheory.CoarseFunctor.Spencer
