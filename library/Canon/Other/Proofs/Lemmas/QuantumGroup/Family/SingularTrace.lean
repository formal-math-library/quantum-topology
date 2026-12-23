import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.LeadingCoefficient
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Parameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Specialise
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.TensorBaseChange

/-!
# Traces of words on the singular vectors of a family

Let the scalars be a principal ideal domain. When the first factor of `L ⊗ U` specialises to a
simple with highest weight `l` exceeding the differences of the weights of `U`, both at a field in
which the scalars embed and at another field, the singular vectors of weight `l + μ` at the latter
are those of the family: both spaces have the rank of the weight space of `μ` in `U`. So the trace
of a word of endomorphisms there is the value of its trace over the scalars.

## Main definitions

* `Canon.WeightRepresentation.baseChangeTensorPower`: extension of scalars on `L ⊗ Z^{⊗n}`.

## Main results

* `Canon.WeightRepresentation.singular_tensor_baseChange_eq`
* `Canon.WeightRepresentation.trace_prod_singularMap_baseChange`
* `Canon.QuantumGroup.regularHom_formalExp_injective`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon

namespace QuantumGroup

open Polynomial in
/-- The formal exponential of a non-zero multiple of the variable is a root of no polynomial. -/
theorem aeval_formalExp_injective {k : Type*} [Field k] [CharZero k] {c : k} (hc : c ≠ 0) :
    Function.Injective (aeval (formalExp c : PowerSeries k) : ℚ[X] → PowerSeries k) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP => ?_
  have h0 : PowerSeries.constantCoeff ((formalExp c : PowerSeries k) - 1) = 0 := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, sub_eq_zero]
    change PowerSeries.coeff 0 (PowerSeries.rescale c (PowerSeries.exp k)) = 1
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have h1 : PowerSeries.coeff 1 ((formalExp c : PowerSeries k) - 1) = c := by
    simp [formalExp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  set y := (formalExp c : PowerSeries k) - 1
  have hy : y ≠ 0 := fun e => hc (by simpa [e] using h1.symm)
  by_contra hne
  have hne' : P.comp (X + 1) ≠ 0 := fun e => hne (by
    have h := congrArg (fun Q : ℚ[X] => Q.comp (X - 1)) e
    simpa [comp_assoc] using h)
  obtain ⟨Q, hQ, hQ0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (P.comp (X + 1)) hne' 0
  rw [map_zero, sub_zero] at hQ hQ0
  have hval : aeval y (P.comp (X + 1)) = 0 := by
    simpa [aeval_comp, y] using hP
  rw [hQ, map_mul, map_pow, aeval_X] at hval
  have hQy : PowerSeries.constantCoeff (aeval y Q) = algebraMap ℚ k (Q.coeff 0) := by
    rw [aeval_def, hom_eval₂, h0, eval₂_at_zero]
    simp
  rcases mul_eq_zero.1 hval with e | e
  · exact hy (eq_zero_of_pow_eq_zero e)
  · rw [e, map_zero] at hQy
    refine hQ0 (X_dvd_iff.2 ?_)
    exact (algebraMap ℚ k).injective (hQy.symm.trans (map_zero _).symm)

/-- The regular parameters embed in formal series by a formal exponential. -/
theorem regularHom_formalExp_injective {k : Type*} [Field k] [CharZero k] {c : k} (hc : c ≠ 0) :
    Function.Injective (regularHom (formalExp c) (isUnit_geom_formalExp c)) := by
  rw [regularHom, IsLocalization.lift_injective_iff]
  refine fun x y => ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg _ (IsLocalization.injective RegularRing regularSubmonoid_le_nonZeroDivisors h)
  · exact congrArg _ (aeval_formalExp_injective hc h)

end QuantumGroup

namespace WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

section Words

variable (T : Type u) [CommRing T] [Algebra S T] [IsDomain S] [IsPrincipalIdealRing S]

/-- The trace of a word of endomorphisms on extended singular vectors is the extension of its
trace. -/
theorem trace_prod_singularMap_baseChange {V : WeightRepresentation R q}
    {V' : WeightRepresentation R (baseParameter T q)} (e : V.baseChange T ≅ V') {ν : X}
    (hν : singular (V.baseChange T) ν = (singular V ν).baseChange T) {α : Type*}
    {f : α → (V ⟶ V)} {f' : α → (V' ⟶ V')}
    (hf : ∀ a, mapBaseChange T (f a) ≫ e.hom = e.hom ≫ f' a) (w : List α) :
    LinearMap.trace T _ (w.map fun a => singularMap (f' a) ν).prod =
      algebraMap S T (LinearMap.trace S _ (w.map fun a => singularMap (f a) ν).prod) := by
  obtain ⟨g, g', hg, hg', hgg'⟩ : ∃ (g : V ⟶ V) (g' : V' ⟶ V'),
      singularMap g ν = (w.map fun a => singularMap (f a) ν).prod ∧
      singularMap g' ν = (w.map fun a => singularMap (f' a) ν).prod ∧
      mapBaseChange T g ≫ e.hom = e.hom ≫ g' := by
    induction w with
    | nil =>
      exact ⟨𝟙 V, 𝟙 V', rfl, rfl, by rw [mapBaseChange_id, Category.id_comp, Category.comp_id]⟩
    | cons a w ih =>
      obtain ⟨g, g', hg, hg', hgg'⟩ := ih
      refine ⟨g ≫ f a, g' ≫ f' a, ?_, ?_, ?_⟩
      · rw [singularMap_comp, hg, List.map_cons, List.prod_cons, Module.End.mul_eq_comp]
      · rw [singularMap_comp, hg', List.map_cons, List.prod_cons, Module.End.mul_eq_comp]
      · rw [mapBaseChange_comp, Category.assoc, hf, ← Category.assoc, hgg', Category.assoc]
  rw [← hg, ← hg', ← trace_singularMap_baseChange T g ν hν,
    show g' = e.inv ≫ mapBaseChange T g ≫ e.hom by rw [hgg', Iso.inv_hom_id_assoc]]
  exact trace_singularMap_congr e _ ν

end Words

section Power

variable (T : Type u) [CommRing T] [Algebra S T]

/-- Extension of scalars on `L ⊗ Z^{⊗n}`. -/
def baseChangeTensorPower (L Z : WeightRepresentation R q) (n : ℕ) :
    (L.tensor (Z.tensorPower n)).baseChange T ≅
      (L.baseChange T).tensor ((Z.baseChange T).tensorPower n) :=
  baseChangeTensor T L (Z.tensorPower n) ≪≫
    MonoidalCategory.tensorIso (Iso.refl (L.baseChange T)) (baseChangePower T Z n)

variable {L Z : WeightRepresentation R q}

/-- An endomorphism of the second factor is carried to that of its extension. -/
theorem baseChangeTensorPower_tensorHom {n : ℕ} {g : Z.tensorPower n ⟶ Z.tensorPower n}
    {g' : (Z.baseChange T).tensorPower n ⟶ (Z.baseChange T).tensorPower n}
    (h : mapBaseChange T g ≫ (baseChangePower T Z n).hom = (baseChangePower T Z n).hom ≫ g') :
    mapBaseChange T (tensorHom (𝟙 L) g) ≫ (baseChangeTensorPower T L Z n).hom =
      (baseChangeTensorPower T L Z n).hom ≫ tensorHom (𝟙 _) g' :=
  hom_ext (baseChange_ext₂ fun a p => congrArg (((1 : T) ⊗ₜ[S] a) ⊗ₜ[T] ·)
    (LinearMap.congr_fun (congrArg Hom.toLinearMap h) (1 ⊗ₜ p)))

/-- An endomorphism at two factors is carried to that of the extensions. -/
theorem baseChangeTensorPower_powerPair (c : tensor Z Z ⟶ tensor Z Z) (n i : ℕ) (h : i + 1 < n) :
    mapBaseChange T (tensorHom (𝟙 L) (powerPair c n i h)) ≫ (baseChangeTensorPower T L Z n).hom =
      (baseChangeTensorPower T L Z n).hom ≫
        tensorHom (𝟙 _) (powerPair (baseChangePair T c) n i h) :=
  baseChangeTensorPower_tensorHom T (baseChangePower_powerPair T c n i h)

/-- An endomorphism at one factor is carried to that of the extension. -/
theorem baseChangeTensorPower_powerSingle (f : Z ⟶ Z) (n i : ℕ) (h : i < n) :
    mapBaseChange T (tensorHom (𝟙 L) (powerSingle f n i h)) ≫ (baseChangeTensorPower T L Z n).hom =
      (baseChangeTensorPower T L Z n).hom ≫
        tensorHom (𝟙 _) (powerSingle (mapBaseChange T f) n i h) :=
  baseChangeTensorPower_tensorHom T (baseChangePower_powerSingle T f n i h)

end Power

end WeightRepresentation

namespace WeightRepresentation

universe u

variable {I : Type} {D : CartanDatum I} {S : Type u} [CommRing S] {q : Sˣ}

section Singular

variable [IsDomain S] [IsPrincipalIdealRing S] {L U : WeightRepresentation D.weightLattice q}
  {l : I → ℤ} (hD : D.IsFiniteType)

include hD

/-- With a simple first factor the singular vectors of `L ⊗ U` at a field have the rank of a
weight space of `U`. -/
theorem finrank_singular_tensor_baseChange (T : Type u) [Field T] [Algebra S T]
    {v : (L.baseChange T).space} {φ : (L.baseChange T).space →ₗ[T] T}
    (h : IsHighest (L.baseChange T) l v φ) (hU : IsBig (U.baseChange T) l) (μ : I → ℤ) :
    Module.finrank T (singular ((L.tensor U).baseChange T) (l + μ)) =
      Module.finrank S (U.weightSpace μ) := by
  rw [(singularCongr (baseChangeTensor T L U) (l + μ)).finrank_eq,
    (h.singularEquiv hD hU μ).finrank_eq]
  exact U.finrank_baseChangeWeightSpace T μ

/-- The singular vectors at a field are those of the family, when the first factor specialises to
simples there and at a field in which the scalars embed. -/
theorem singular_tensor_baseChange_eq {K : Type u} [Field K] [Algebra S K]
    (hK : Function.Injective (algebraMap S K)) {vK : (L.baseChange K).space}
    {φK : (L.baseChange K).space →ₗ[K] K} (hLK : IsHighest (L.baseChange K) l vK φK)
    (hUK : IsBig (U.baseChange K) l) (T : Type u) [Field T] [Algebra S T]
    {v : (L.baseChange T).space} {φ : (L.baseChange T).space →ₗ[T] T}
    (h : IsHighest (L.baseChange T) l v φ) (hU : IsBig (U.baseChange T) l) (μ : I → ℤ) :
    singular ((L.tensor U).baseChange T) (l + μ) =
      (singular (L.tensor U) (l + μ)).baseChange T := by
  have := hD.1
  refine (L.tensor U).singular_baseChange_eq_of_finrank (l + μ) (le_of_eq ?_)
  rw [finrank_singular_tensor_baseChange hD T h hU μ,
    ← finrank_singular_tensor_baseChange hD K hLK hUK μ,
    (L.tensor U).singular_baseChange_eq_of_injective K hK (l + μ), finrank_baseChange_singular]

end Singular

end WeightRepresentation

end Canon
