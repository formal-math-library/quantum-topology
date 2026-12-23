import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Derivations
import Canon.Lemmas.MainEquivalence.AffineImages.InjectiveLocalization
import Canon.Lemmas.MainEquivalence.AffineImages.NoetherianOperators
import Canon.Lemmas.MainEquivalence.Reducible.EtaleImage

/-!
# Restrictions of injective modules over the operators to principal open sets

The restriction of an injective module over the differential operators of a smooth algebra to a
principal open set is injective.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.injective_inverseImage_away`
-/

universe u

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals SatakeTheory.MainEquivalence
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Spencer

attribute [local instance] functionsModule

variable {k R S : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]

/-- A derivation as a differential operator. -/
def derivationOperator (δ : Derivation k R R) : differentialOperators k R :=
  ⟨(δ : R →ₗ[k] R), 1, Derivation.isDifferentialOperatorLE_one _⟩

variable [Algebra ℚ k] [Algebra.Smooth k R]

/-- Functions and derivations generate the ring of operators. -/
theorem mem_of_derivationOperator_mem (L : Subring (differentialOperators k R))
    (hL : ∀ r, mulOperator r ∈ L) (hD : ∀ δ, derivationOperator δ ∈ L)
    (θ : differentialOperators k R) : θ ∈ L := by
  let K : Subalgebra k (Module.End k R) :=
    { carrier := {P | ∃ θ ∈ L, θ.1 = P}
      mul_mem' := by
        rintro _ _ ⟨θ, hθ, rfl⟩ ⟨η, hη, rfl⟩
        exact ⟨θ * η, mul_mem hθ hη, rfl⟩
      add_mem' := by
        rintro _ _ ⟨θ, hθ, rfl⟩ ⟨η, hη, rfl⟩
        exact ⟨θ + η, add_mem hθ hη, rfl⟩
      algebraMap_mem' := fun c => ⟨mulOperator (algebraMap k R c), hL _,
        LinearMap.ext fun p => (Algebra.smul_def c p).symm⟩ }
  have hK : differentialOperators k R ≤ K := by
    refine adjoin_derivations_eq_of_smooth.symm.le.trans (Algebra.adjoin_le ?_)
    rintro _ (⟨r, rfl⟩ | ⟨δ, rfl⟩)
    · exact ⟨mulOperator r, hL r, rfl⟩
    · exact ⟨derivationOperator δ, hD δ, rfl⟩
  obtain ⟨η, hη, h⟩ := hK θ.2
  exact (Subtype.ext h : η = θ) ▸ hη

/-- Localisations of injective modules over the operators are injective. -/
theorem injective_of_localization [IsNoetherianRing (differentialOperators k R)]
    [Algebra.Etale R S] (f : R) [IsLocalization.Away f S]
    {J : ModuleCat.{u} (differentialOperators k R)} [Injective J]
    {M : ModuleCat.{u} (differentialOperators k S)} (ι : J →+ M)
    (hι : ∀ P j, ι (P • j) = extendOperator k R S P • ι j)
    (hsurj : ∀ x, ∃ n j, (mulOperator (algebraMap R S f) : differentialOperators k S) ^ n • x = ι j)
    (hker : ∀ j, ι j = 0 → ∃ n, (mulOperator f : differentialOperators k R) ^ n • j = 0) :
    Injective M := by
  let _ : Module ℚ M := Module.compHom M
    ((algebraMap k (differentialOperators k S)).comp (algebraMap ℚ k))
  have hJ : Module.Baer (differentialOperators k R) J :=
    Module.Baer.of_injective ((Module.injective_iff_injective_object _ J).2 inferInstance)
  obtain ⟨g, hg⟩ : ∃ g, algebraMap R S f * g = 1 :=
    (IsLocalization.Away.algebraMap_isUnit (S := S) f).exists_right_inv
  have hD (L : Subring (differentialOperators k R)) (hL : ∀ P, Commute
      (P * mulOperator f - mulOperator f * P) (mulOperator f) → P ∈ L) (P) : P ∈ L := by
    refine mem_of_derivationOperator_mem L (fun r => hL _ ?_) (fun δ => hL _ ?_) P
    · rw [sub_eq_zero.2 ((Commute.all r f).map mulOperator).eq]
      exact Commute.zero_left _
    · have h : derivationOperator δ * mulOperator f - mulOperator f * derivationOperator δ =
          mulOperator (δ f) := Subtype.ext (LinearMap.ext fun x => by
        change δ (f * x) - f * δ x = δ f * x
        rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm])
      rw [h]
      exact (Commute.all (δ f) f).map mulOperator
  obtain ⟨r, hr, hrP, hrg⟩ := hJ.exists_retraction_of_localization (u := extendOperator k R S)
    (w := mulOperator g) (X := (Injective.under M : ModuleCat _)) hD
    (by rw [extendOperator_mulOperator, ← map_mul, hg, map_one])
    (by rw [extendOperator_mulOperator, ← map_mul, mul_comm, hg, map_one]) ι hι
    (by rwa [extendOperator_mulOperator]) hker (Injective.ι M).hom
    ((ModuleCat.mono_iff_injective (Injective.ι M)).1 inferInstance)
  have hrg (n : ℕ) (x) : r ((mulOperator (g ^ n) : differentialOperators k S) • x) =
      (mulOperator (g ^ n) : differentialOperators k S) • r x := by
    induction n generalizing x with
    | zero => rw [pow_zero, map_one, one_smul, one_smul]
    | succ n ih => rw [pow_succ', map_mul, mul_smul, hrg, ih, mul_smul]
  have hL (P : differentialOperators k S) (x) : r (P • x) = P • r x := by
    refine operator_induction (A := R) (p := fun P => ∀ x, r (P • x) = P • r x)
      (fun P P' hP hP' x => ?_) (fun s P x => ?_) P x
    · rw [add_smul, map_add, hP, hP', add_smul]
    · obtain ⟨n, a, h⟩ := IsLocalization.Away.surj f s
      have hs : s = algebraMap R S a * g ^ n := by
        rw [← h, mul_assoc, ← mul_pow, hg, one_pow, mul_one]
      rw [hs, map_mul, ← extendOperator_mulOperator, mul_assoc, mul_smul, mul_smul, hrP, hrg, hrP,
        mul_smul, mul_smul]
  exact Retract.injective (Y := Injective.under M)
    { i := Injective.ι M
      r := ModuleCat.ofHom { toFun := r, map_add' := map_add r, map_smul' := hL }
      retract := ModuleCat.hom_ext (LinearMap.ext hr) }

/-- **Restrictions of injective modules** to principal open sets are injective. -/
theorem injective_inverseImage_away [IsNoetherianRing (differentialOperators k R)] (f : R)
    [IsLocalization.Away f S] (J : ModuleCat.{u} (differentialOperators k R)) [Injective J] :
    Injective ((inverseImage k R S).obj J) := by
  have : Algebra.Etale R S := .of_isLocalizationAway f
  have hloc : IsLocalizedModule (Submonoid.powers f) (TensorProduct.mk R S J 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) S _).2
      (TensorProduct.isBaseChange R J S)
  refine injective_of_localization f (toInverseImage S J) (toInverseImage_smul J) (fun x => ?_)
    fun j hj => ?_
  · obtain ⟨⟨j, _, n, rfl⟩, h⟩ := hloc.surj (toTensor J x)
    refine ⟨n, j, ?_⟩
    rw [← map_pow, ← map_pow]
    exact (inducedAction_mulOperator J (mulOperator_smul J) _ _).trans
      ((algebraMap_smul S (f ^ n) (toTensor J x)).trans h)
  · obtain ⟨⟨_, n, rfl⟩, h⟩ := hloc.exists_of_eq (x₁ := j) (x₂ := 0) (hj.trans (map_zero _).symm)
    exact ⟨n, by rw [← map_pow, mulOperator_smul]; exact h.trans (smul_zero _)⟩

end SatakeTheory.CoarseFunctor.Spencer
