import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.LocalRightAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Coordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.ClosedActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ClosedStructure

/-!
# Objects whose products with compact objects are compact

In a monoidal triangulated category these objects are closed under triangles, retracts and products
and contain the unit.  If there are compact generators, then internal homomorphisms out of them
preserve coproducts.  Compact objects are of this kind if products of compact generators are
compact.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.keepsCompact`: the objects.
* `SatakeTheory.CoarseFunctor.preservesCoproducts_ihom_of_keepsCompact`: internal homomorphisms.
* `SatakeTheory.CoarseFunctor.CoordinateFamily.keepsCompact_obj`: members of a family of coordinates.
* `SatakeTheory.CoarseFunctor.prop_of_conservative`: compact objects.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory Pretriangulated CategoryTheory.Triangulated
open CategoryTheory.Triangulated.CompactThick
open scoped ZeroObject

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Conservative

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] {A : Type w} {B : A → Type*}
  [∀ a, Category (B a)] [∀ a, Preadditive (B a)] [∀ a, HasShift (B a) ℤ] {L : ∀ a, B a ⥤ C}
  {R : ∀ a, C ⥤ B a} (adj : ∀ a, L a ⊣ R a) [∀ a, (R a).CommShift ℤ]
  (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X)
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] [HasCoproducts.{w} C] [∀ a, HasZeroObject (B a)]
  [∀ a (n : ℤ), (shiftFunctor (B a) n).Additive] [∀ a, Pretriangulated (B a)]
  [∀ a, HasCoproducts.{w} (B a)] [∀ a, (R a).IsTriangulated]
  [∀ a (J : Type w), PreservesColimitsOfShape (Discrete J) (R a)]
  (hB : ∀ a, HasCompactGenerators.{w} (B a))

include adj hR hB

/-- **Compact objects along conservative functors** are built from images of compact objects. -/
theorem prop_of_conservative (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts]
    (hQ : ∀ a K, factorsFiniteSums.{w} (B a) K → Q ((L a).obj K)) {X : C}
    (hX : factorsFiniteSums.{w} C X) : Q X := by
  have h (a) := (hB a).1
  have := CompactLocalizing.locallySmall_of_conservative R adj hR
  choose ι G hG hdet using fun a => (hB a).2
  exact prop_of_factorsFiniteSums (fun i : Σ a, ι a => (L i.1).obj (G i.1 i.2)) Q
    (fun i => factorsFiniteSums_obj (adj i.1) (hG i.1 i.2)) (fun i => hQ _ _ (hG i.1 i.2))
    (fun Z hZ => isZero_of_conservative adj hR hdet fun a i n => hZ ⟨a, i⟩ n) hX

end Conservative

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D]

variable (D) in
/-- The objects whose products with compact objects are compact. -/
def keepsCompact : ObjectProperty D := fun A =>
  ∀ K, factorsFiniteSums.{w} D K → factorsFiniteSums.{w} D (A ⊗ K)

theorem keepsCompact_unit : keepsCompact.{w} D (𝟙_ D) := fun K hK =>
  (factorsFiniteSums.{w} D).prop_of_iso (λ_ K).symm hK

variable [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

instance : (keepsCompact.{w} D).IsStableUnderRetracts where
  of_retract r h K hK := (factorsFiniteSums.{w} D).prop_of_retract (r.map (tensorRight K)) (h K hK)

variable [HasCoproducts.{w} D]

section Right

variable [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]

instance : (keepsCompact.{w} D).IsTriangulated where
  exists_zero := ⟨0, isZero_zero D, fun K _ =>
    ((factorsFiniteSums.{w} D).inverseImage (tensorRight K)).prop_zero⟩
  isStableUnderShiftBy n := ⟨fun _ hA K hK =>
    ((factorsFiniteSums.{w} D).inverseImage (tensorRight K)).le_shift n _ (hA K hK)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ K hK =>
    ((factorsFiniteSums.{w} D).inverseImage (tensorRight K)).ext_of_isTriangulatedClosed₂ T hT
      (h₁ K hK) (h₃ K hK)

/-- **Members of a family of coordinates** keep compact objects if the largest one does. -/
theorem CoordinateFamily.keepsCompact_obj {ι : Type*} [DecidableEq ι] [Fintype ι]
    (F : CoordinateFamily D ι) (h : keepsCompact.{w} D (F.obj Finset.univ)) (I : Finset ι) :
    keepsCompact.{w} D (F.obj I) := by
  obtain ⟨J, rfl⟩ := compl_surjective I
  induction J using Finset.induction_on with
  | empty => simpa using h
  | insert i J hi ih =>
    have e : insert i (insert i J)ᶜ = Jᶜ := by
      ext j
      by_cases hj : j = i <;> simp [hj, hi]
    have h' : keepsCompact.{w} D (F.obj (insert i (insert i J)ᶜ)) := by rwa [e]
    obtain ⟨δ, hδ⟩ := F.exists_distinguished (i := i) (I := (insert i J)ᶜ) (by simp)
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hδ keepsCompact_unit h'

end Right

variable [∀ M : D, (tensorLeft M).CommShift ℤ] [∀ M : D, (tensorLeft M).IsTriangulated]

/-- **Internal homomorphisms preserve coproducts** if products with compact objects are compact. -/
theorem preservesCoproducts_ihom_of_keepsCompact [MonoidalClosed D]
    (hD : HasCompactGenerators.{w} D) {A : D} (hA : keepsCompact.{w} D A) (J : Type w) :
    PreservesColimitsOfShape (Discrete J) (ihom A) :=
  have ⟨_, _, _, hG, hdet⟩ := hD
  preservesCoproducts_ihom hG hdet A (fun i => hA _ (hG i)) J

variable [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]
  [IsTriangulated D] {A : Type w} {B : A → Type*} [∀ a, Category (B a)] [∀ a, Preadditive (B a)]
  [∀ a, HasShift (B a) ℤ] {L : ∀ a, B a ⥤ D} {R : ∀ a, D ⥤ B a} (adj : ∀ a, L a ⊣ R a)
  [∀ a, (R a).CommShift ℤ] (hR : ∀ X : D, (∀ a, IsZero ((R a).obj X)) → IsZero X)
  [∀ a, HasZeroObject (B a)] [∀ a (n : ℤ), (shiftFunctor (B a) n).Additive]
  [∀ a, Pretriangulated (B a)] [∀ a, HasCoproducts.{w} (B a)] [∀ a, (R a).IsTriangulated]
  [∀ a (J : Type w), PreservesColimitsOfShape (Discrete J) (R a)]
  (hB : ∀ a, HasCompactGenerators.{w} (B a))

include adj hR hB

/-- **Products of compact objects are compact** if this holds for images of compact objects along
jointly conservative functors. -/
theorem factorsFiniteSums_le_keepsCompact (h : ∀ a b K K', factorsFiniteSums.{w} (B a) K →
      factorsFiniteSums.{w} (B b) K' → factorsFiniteSums.{w} D ((L a).obj K ⊗ (L b).obj K')) :
    factorsFiniteSums.{w} D ≤ keepsCompact.{w} D := fun _ hX =>
  prop_of_conservative adj hR hB _ (fun a K hK Y hY => by
    let Q := (factorsFiniteSums.{w} D).inverseImage (tensorLeft ((L a).obj K))
    have : Q.IsStableUnderRetracts := ⟨fun r h =>
      (factorsFiniteSums.{w} D).prop_of_retract (r.map (tensorLeft ((L a).obj K))) h⟩
    exact prop_of_conservative adj hR hB Q (fun b K' hK' => h a b K K' hK hK') hY) hX

end SatakeTheory.CoarseFunctor
