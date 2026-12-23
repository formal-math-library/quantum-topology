import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaClass
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ColocalArrows
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.TensorArrows

/-!
# Tensor products of colocal arrows of sheaves

Let pullback of sheaves along a map of prestacks have a right adjoint that satisfies the projection
formula.  A tensor product of arrows of sheaves is colocal for pullback when all factors are and all
but one are isomorphisms of sheaves that are pulled back.

## Main results

* `SatakeTheory.exists_projection_of_hasCompactUnits`: the projection formula.
* `SatakeTheory.isColocal_tensor`: tensor products of colocal arrows.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators DerivedGeometry
open DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {U V : Prestack k} {φ : U ⟶ V}

/-- **The projection formula** for push-forward along maps with compact units, in the monoidal
homotopy categories. -/
theorem exists_projection_of_hasCompactUnits [Quasicategory (DGAlgebra k)]
    (hφ : leftFibrations (dgPointsMap φ))
    (h : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra V) (dgPointsMap φ)) :
    ∃ (G : sheafColours U ⥤ sheafColours V) (adj : colourPullback φ ⊣ G),
      ∀ A B, IsIso (adj.projectionMapRight A B) := by
  obtain ⟨-, G, adj, -, hG⟩ := exists_pushforward_of_hasCompactUnits φ hφ h
  have : (colourPullback φ).IsLeftAdjoint := isLeftAdjoint_colourFunctor _ adj
  exact ⟨_, CategoryTheory.Adjunction.ofIsLeftAdjoint _, fun A B =>
    isIso_projectionMapRight _ adj hG _ A B⟩

/-- Arrows of sheaves are colocal for pullback when they are in the monoidal homotopy category. -/
theorem isColocal_toSheafColours_iff {w w' : qcohHo.obj (op U)} {e : w ⟶ w'} :
    IsColocal (colourPullback φ) ((toSheafColours U).map e) ↔ IsColocal (sheafPullback φ) e :=
  have : (toSheafColours U).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor U)
  have : (toSheafColours V).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor V)
  isColocal_map_iff (E := toSheafColours V) (E' := toSheafColours U) (Φ := sheafPullback φ)
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).symm

variable (φ) in
/-- The arrow is an isomorphism of sheaves that are pulled back. -/
def IsPulledIso {w w' : qcohHo.obj (op U)} (e : w ⟶ w') : Prop :=
  IsIso e ∧ (sheafPullback φ).essImage w

variable {K : SSet.{u + 1}} [Quasicategory K] {n : ℕ} {a : Fin n → (K ⟶ (QCoh U : SSet.{u + 1}))}
  {x : K ⟶ (QCohTensor U : SSet.{u + 1})} {r : Fin n → (K ⊗ Δ[1] ⟶ (QCohTensor U : SSet.{u + 1}))}
  {b : K ⟶ (QCoh U : SSet.{u + 1})} {t : K ⊗ Δ[1] ⟶ (QCohTensor U : SSet.{u + 1})}
  (ht : IsPointwiseTensorOf (qcohProj U) a x r b t)

include ht in
/-- **Tensor products of colocal arrows** are colocal when all factors but one are isomorphisms of
sheaves that are pulled back. -/
theorem isColocal_tensor {G : sheafColours U ⥤ sheafColours V} (adj : colourPullback φ ⊣ G)
    (hadj : ∀ A B, IsIso (adj.projectionMapRight A B)) {v v' : hoFunctor.obj K} (m : v ⟶ v')
    (hC : ∀ i, IsColocal (sheafPullback φ) ((hoFunctor.map (a i)).toFunctor.map m))
    (hG : ∀ i j, ¬ IsPulledIso φ ((hoFunctor.map (a i)).toFunctor.map m) →
      ¬ IsPulledIso φ ((hoFunctor.map (a j)).toFunctor.map m) → i = j) :
    IsColocal (sheafPullback φ) ((hoFunctor.map b).toFunctor.map m) := by
  let 𝒞 : MorphismProperty (sheafColours U) := fun _ _ e => IsColocal (colourPullback φ) e
  let 𝒢 : MorphismProperty (sheafColours U) := fun w _ e =>
    IsIso e ∧ (colourPullback φ).essImage w
  have h𝒞 : 𝒞.RespectsIso := .of_respects_arrow_iso _ fun f g e h =>
    IsColocal.of_iso h (Arrow.leftFunc.mapIso e).symm (Arrow.rightFunc.mapIso e).symm e.inv.w
  have h𝒢 : 𝒢.RespectsIso := .of_respects_arrow_iso _ fun f g e h =>
    ⟨((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).1 h.1,
      h.2.ofIso (Arrow.leftFunc.mapIso e)⟩
  have key : ∀ i, IsPulledIso φ ((hoFunctor.map (a i)).toFunctor.map m) →
      𝒢 (imageArrow (C := sheafTensor U) (a i) m) := fun i ⟨hi, b, ⟨j⟩⟩ =>
    ⟨(toSheafColours U).map_isIso _, (toSheafColours V).obj b,
      ⟨((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).app b).symm ≪≫
        (toSheafColours U).mapIso j⟩⟩
  refine isColocal_toSheafColours_iff.1 (property_tensor_map (C := sheafTensor U) (𝒢 := 𝒢)
    (𝒞 := 𝒞) ht (fun _ _ e h => have := h.1; isColocal_of_isIso)
      ⟨inferInstance, ⟨𝟙_ _, ⟨(Functor.Monoidal.εIso (colourPullback φ)).symm⟩⟩⟩ ?_ ?_ m
        (fun i => isColocal_toSheafColours_iff.2 (hC i)) fun i j hi hj =>
          hG i j (fun h => hi (key i h)) fun h => hj (key j h))
  · rintro w w' y y' u v ⟨hu, b, ⟨i⟩⟩ ⟨hv, b', ⟨i'⟩⟩
    exact ⟨inferInstance, b ⊗ b', ⟨(Functor.Monoidal.μIso (colourPullback φ) b b').symm ≪≫
      (i ⊗ᵢ i')⟩⟩
  · rintro w w' y y' u v hu ⟨hv, b, ⟨i⟩⟩
    have := hadj w b
    have := hadj w' b
    refine (IsColocal.whiskerRight adj hu b).of_iso (whiskerLeftIso w i.symm)
      (whiskerLeftIso w' ((asIso v).symm ≪≫ i.symm)) ?_
    simp [MonoidalCategory.tensorHom_def, whisker_exchange]

end SatakeTheory

end
