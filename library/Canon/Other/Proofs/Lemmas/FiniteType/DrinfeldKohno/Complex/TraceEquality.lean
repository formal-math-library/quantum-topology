import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Letters
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.TraceValue
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.CompressedLetters

/-!
# Equal traces of words in the letters, classical and quantum

Let a family over the regular parameters have at the formal point the traces of products of its
compressed letters given by the series of the classical letters. Then at a complex parameter of
the domain where the first factor of the family specialises to a simple with big highest weight,
the traces of products of the classical letters at that parameter and of the compressed letters of
the specialised family agree.

## Main results

* `Canon.WeightRepresentation.singularMap_list_prod`
* `Canon.WeightRepresentation.trace_prod_letter_eq_compressed`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

universe u v w

/-- The restriction of a product of endomorphisms to singular vectors is that of the
restrictions. -/
theorem singularMap_list_prod {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X]
    {R : RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ} {V : WeightRepresentation R q} (ν : X)
    {α : Type*} (f : α → CategoryTheory.End V) (w : List α) :
    singularMap ((w.map f).prod : CategoryTheory.End V) ν =
      (w.map fun a => singularMap (f a) ν).prod := by
  induction w with
  | nil => exact singularMap_id V ν
  | cons a w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, CategoryTheory.End.mul_def,
      singularMap_comp, ih, Module.End.mul_eq_comp]

open FiniteType KZ QuantumGroup SerreAlgebra

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {Y₀ : Type} [AddCommGroup Y₀]
  [Module ℂ Y₀] [LieRingModule (D.lieAlgebra ℂ) Y₀] [LieModule ℂ (D.lieAlgebra ℂ) Y₀]
  [FiniteDimensional ℂ Y₀] {π₀ πZ : Module.End ℂ Y₀} {U : Type} {γ : U → Module.End ℂ Y₀}
  {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}
  {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
  {E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
  {qA : RegularRingˣ} {Y L Z : WeightRepresentation D.weightLattice qA} {iL : L ⟶ Y}
  {iZ : Z ⟶ Y} {pL : Y ⟶ L} {pZ : Y ⟶ Z} {c : Y.tensor Y ⟶ Y.tensor Y}
  {cZ : Z.tensor Z ⟶ Z.tensor Z} {gZ : U → (Z ⟶ Z)} {N : ℕ}

/-- The traces of products of the classical letters at `ℏ` and of the compressed letters of the
family at `v = exp (a ℏ)` agree, if at the formal point `v = exp (a ℏ)` the traces of the latter
are the traces of the series of the former. -/
theorem trace_prod_letter_eq_compressed (hD : D.IsFiniteType) (ht : IsQuasitriangularTensor t)
    (hΦ : Φ.val = associatorAt t kzSeries) (hE : E.val = halfExp t)
    (h₀ : ∀ x, Commute π₀ (LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y₀ x))
    (hZ : ∀ x, Commute πZ (LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y₀ x))
    (hγ : ∀ u x, Commute (γ u) (LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y₀ x))
    (hπγ : ∀ u, Commute πZ (γ u)) {a : ℂ}
    [Algebra RegularRing (PowerSeries ℂ)]
    (hinj : Function.Injective (algebraMap RegularRing (PowerSeries ℂ)))
    (hφ : algebraMap RegularRing (PowerSeries ℂ) regularVar = (formalExp a : PowerSeries ℂ))
    [Algebra RegularRing ℂ] {ℏ : ℂ}
    (hψ : algebraMap RegularRing ℂ regularVar = Complex.exp (a * ℏ))
    (hℏ : ℏ ∈ braidDomain Y₀ (N + 1) t) {K : Type} [Field K] [Algebra RegularRing K]
    (hK : Function.Injective (algebraMap RegularRing K)) {l : I → ℤ}
    {vK : (L.baseChange K).space} {φK : (L.baseChange K).space →ₗ[K] K}
    (hLK : IsHighest (L.baseChange K) l vK φK) (hUK : IsBig ((Z.tensorPower N).baseChange K) l)
    {vC : (L.baseChange ℂ).space} {φC : (L.baseChange ℂ).space →ₗ[ℂ] ℂ}
    (hLC : IsHighest (L.baseChange ℂ) l vC φC) (hUC : IsBig ((Z.tensorPower N).baseChange ℂ) l)
    (μ : I → ℤ)
    (hformal : ∀ (w : List (TwistLetter N U)) (m : ℕ),
      ∃ h : ∀ v ∈ letterSpace D π₀ πZ N (l + μ),
        PowerSeries.coeff m (wordSeries (letterPlace γ) Φ E (w.flatMap letterWord)) v ∈
          letterSpace D π₀ πZ N (l + μ),
      PowerSeries.coeff m (LinearMap.trace (PowerSeries ℂ) _ (singularMap
        ((w.map (compressedLetter (mapBaseChange (PowerSeries ℂ) iL)
          (mapBaseChange (PowerSeries ℂ) iZ) (mapBaseChange (PowerSeries ℂ) pL)
          (mapBaseChange (PowerSeries ℂ) pZ) (baseChangePair (PowerSeries ℂ) c)
          (baseChangePair (PowerSeries ℂ) cZ) (fun u => mapBaseChange (PowerSeries ℂ) (gZ u))
          N)).prod : CategoryTheory.End _) (l + μ))) =
        LinearMap.trace ℂ (letterSpace D π₀ πZ N (l + μ)) ((PowerSeries.coeff m
          (wordSeries (letterPlace γ) Φ E (w.flatMap letterWord))).restrict h))
    (w : List (TwistLetter N U)) :
    LinearMap.trace ℂ (letterSpace D π₀ πZ N (l + μ)) (w.map fun b =>
        (wordOperator t (letterPlace γ) (letterWord b) ℏ).restrict
          (wordOperator_letterWord_mem_letterSpace ht hℏ h₀ hZ hγ hπγ b)).prod =
      LinearMap.trace ℂ _ (w.map fun b => singularMap (compressedLetter (mapBaseChange ℂ iL)
        (mapBaseChange ℂ iZ) (mapBaseChange ℂ pL) (mapBaseChange ℂ pZ) (baseChangePair ℂ c)
        (baseChangePair ℂ cZ) (fun u => mapBaseChange ℂ (gZ u)) N b) (l + μ)).prod := by
  have hf : ∀ (T : Type) [CommRing T] [Algebra RegularRing T] (b : TwistLetter N U),
      mapBaseChange T (compressedLetter iL iZ pL pZ c cZ gZ N b) ≫
          (baseChangeTensorPower T L Z N).hom =
        (baseChangeTensorPower T L Z N).hom ≫ compressedLetter (mapBaseChange T iL)
          (mapBaseChange T iZ) (mapBaseChange T pL) (mapBaseChange T pZ) (baseChangePair T c)
          (baseChangePair T cZ) (fun u => mapBaseChange T (gZ u)) N b :=
    fun T _ _ b => baseChangeTensorPower_compressedLetter T b
  have := hD.1
  rw [trace_prod_singularMap_baseChange ℂ (baseChangeTensorPower ℂ L Z N)
    (singular_tensor_baseChange_eq hD hK hLK hUK ℂ hLC hUC μ) (hf ℂ) w]
  refine trace_prod_letter_eq_value hΦ hE
    (fun z hz => wordOperator_letterWord_mem_letterSpace ht hz h₀ hZ hγ hπγ)
    (algebraMap RegularRing (PowerSeries ℂ)) hφ w (fun m => ?_) hℏ (algebraMap RegularRing ℂ) hψ
  rw [← trace_prod_singularMap_baseChange (PowerSeries ℂ)
      (baseChangeTensorPower (PowerSeries ℂ) L Z N)
    ((L.tensor (Z.tensorPower N)).singular_baseChange_eq_of_injective _ hinj (l + μ))
    (hf (PowerSeries ℂ)) w, ← singularMap_list_prod]
  exact (hformal w m).2

end Canon.WeightRepresentation

end
