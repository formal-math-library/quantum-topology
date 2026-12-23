import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleTransformations
import Canon.Lemmas.PrTensor.Proofs.GridCells.Squares
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopPlanes
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredPlaneHom

/-!
# Functors of centered bimodule categories as transformations of squares

The diagram of a centered bimodule category is a square.  A transformation between two such squares
with the sides of that of a functor is that of a functor, up to an isomorphism that is an identity
on the sides.  The modifications between the transformations of two functors that are identities on
the sides are those of the transformations between the functors.

## Main results

* `PrTensor.PlaneDiagrams.exists_functor_iso`: the functors.
* `PrTensor.PlaneDiagrams.existsUnique_map_eq`: the transformations.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open Canon.Bridge.PrTensorCells
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Diagrams
open PrTensor.AlgebraPoints (shapeMap)

namespace PrTensor

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}

/-- The restriction of the morphisms of two squares to a side. -/
abbrev sideFunctor (P Q : PlaneData k ⦋1⦌ ⦋1⦌) (t : Fin 2 × Fin 2) :
    PlaneHom P Q ⥤ PlaneHom (planeOn (I := squareShape) P (side t))
      (planeOn (I := squareShape) Q (side t)) :=
  PlaneHom.restrictFunctor (side t 0).toOrderHom (side t 1).toOrderHom

/-- The morphisms of squares of functors have the same sides. -/
theorem sideFunctor_centeredPlaneHom (F G : M ⟶ N) (t : Fin 2 × Fin 2) :
    (sideFunctor _ _ t).obj ((centeredPlaneHomFunctor M N).obj F) =
      (sideFunctor _ _ t).obj ((centeredPlaneHomFunctor M N).obj G) :=
  match t with
  | (0, 0) => eq_of_heq ((centeredPlaneHomFunctor_right F).trans
      (centeredPlaneHomFunctor_right G).symm)
  | (0, 1) => eq_of_heq ((centeredPlaneHomFunctor_left F).trans
      (centeredPlaneHomFunctor_left G).symm)
  | (1, 0) => eq_of_heq ((centeredPlaneHomFunctor_target F).trans
      (centeredPlaneHomFunctor_target G).symm)
  | (1, 1) => eq_of_heq ((centeredPlaneHomFunctor_source F).trans
      (centeredPlaneHomFunctor_source G).symm)

/-- An icon is the identity on the four sides of a square exactly when its restrictions are. -/
theorem fixesSquare_iff {P Q : PlaneData k ⦋1⦌ ⦋1⦌} {F G : PlaneHom P Q} {η : F ⟶ G} :
    PlaneHom.FixesSquare η ↔ ∀ t, (sideFunctor P Q t).map η ≍ 𝟙 ((sideFunctor P Q t).obj F) :=
  ⟨fun h t => match t with
    | (0, p) => h.fixesP p
    | (1, p) => h.fixesQ p, fun h => ⟨fun p => h (0, p), fun p => h (1, p)⟩⟩

/-- A morphism of the planes of two centered bimodule categories with the sides of one of a functor
is isomorphic to that of a functor, by an isomorphism that is an identity on the sides. -/
theorem exists_iso_centeredPlaneHom {G : PlaneHom (bimodPlane M) (bimodPlane N)} (F₀ : M ⟶ N)
    (hG : ∀ t, (sideFunctor _ _ t).obj G =
      (sideFunctor _ _ t).obj ((centeredPlaneHomFunctor M N).obj F₀)) :
    ∃ (F : M ⟶ N) (u : G ≅ (centeredPlaneHomFunctor M N).obj F), PlaneHom.FixesSquare u.hom := by
  have hA : G.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id ≍
      PlaneHom.id (objPlane A (Fin 2)) :=
    (heq_of_eq (hG (0, 1))).trans (centeredPlaneHomFunctor_left F₀)
  have hB : G.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id ≍
      PlaneHom.id (objPlane B (Fin 2)) :=
    (heq_of_eq (hG (0, 0))).trans (centeredPlaneHomFunctor_right F₀)
  have hC : G.restrict OrderHom.id (SimplexCategory.δ (1 : Fin 2)).toOrderHom ≍
      PlaneHom.id (onePlane C) :=
    (heq_of_eq (hG (1, 1))).trans (centeredPlaneHomFunctor_source F₀)
  have hD : G.restrict OrderHom.id (SimplexCategory.δ (0 : Fin 2)).toOrderHom ≍
      PlaneHom.id (onePlane D) :=
    (heq_of_eq (hG (1, 0))).trans (centeredPlaneHomFunctor_target F₀)
  rw [SimplexCategory.δ_one_eq_const] at hA hC
  rw [SimplexCategory.δ_zero_eq_const] at hB hD
  exact exists_centeredPlaneHomFunctor_iso G hA hB hC hD

/-- A morphism is an identity if its inverse is. -/
theorem exists_eq_eqToHom_of_inv {C : Type*} [Category C] {x y : C} {u : x ≅ y}
    (h : ∃ h, u.hom = eqToHom h) : ∃ h, u.inv = eqToHom h := by
  obtain ⟨h, hu⟩ := h
  subst h
  obtain rfl : u = Iso.refl x := Iso.ext hu
  exact ⟨rfl, rfl⟩

namespace PlaneDiagrams

variable (W : PlaneDiagrams k) {X Y : Diagrams (NDelta.over.{u + 2} squareShape) (PrOp2.{u} k)}
  (hX : X = W.obj (bimodPlane M)) (hY : Y = W.obj (bimodPlane N))

/-- The restriction of the transformations of morphisms of squares to a side. -/
theorem between_comp_side (t : Fin 2 × Fin 2) :
    W.between hX hY ⋙ restrictFunctor (shapeMap (side t)) X Y =
      sideFunctor _ _ t ⋙ W.between (restrict_eq hX (side t)) (restrict_eq hY (side t)) :=
  W.between_comp_restrictFunctor hX hY rfl _ _

/-- A transformation between the diagrams of two centered bimodule categories that is that of a
morphism of planes, up to isomorphism, and has the sides of that of a functor is that of a functor,
up to an isomorphism that is an identity on the sides. -/
theorem exists_functor_iso {σ : X ⟶ Y} {G₀ : PlaneHom (bimodPlane M) (bimodPlane N)}
    (α₀ : (W.between hX hY).obj G₀ ≅ σ) (F₀ : M ⟶ N)
    (hσ : ∀ t, restrictMap (shapeMap (side t)) σ = restrictMap (shapeMap (side t))
      ((W.between hX hY).obj ((centeredPlaneHomFunctor M N).obj F₀))) :
    ∃ (F : M ⟶ N) (β : (W.between hX hY).obj ((centeredPlaneHomFunctor M N).obj F) ≅ σ),
      ∀ t, ∃ h, (restrictFunctor (shapeMap (side t)) X Y).map β.hom = eqToHom h := by
  obtain ⟨G, α, hG⟩ := W.exists_planeHom_of_parts hX hY side α₀ areParts_side
    (K := fun t => (sideFunctor _ _ t).obj ((centeredPlaneHomFunctor M N).obj F₀))
    (fun t t' J r r' h => homOn_heq_of_comp h _)
    fun t => (hσ t).trans (Functor.congr_obj (W.between_comp_side hX hY t) _)
  obtain ⟨F, u, hu⟩ := exists_iso_centeredPlaneHom F₀ fun t => (hG t).1
  refine ⟨F, (W.between hX hY).mapIso u.symm ≪≫ α, fun t => ?_⟩
  have h : (sideFunctor _ _ t).obj G =
      (sideFunctor _ _ t).obj ((centeredPlaneHomFunctor M N).obj F) :=
    (hG t).1.trans (sideFunctor_centeredPlaneHom F₀ F t)
  obtain ⟨h₁, e₁⟩ := exists_eq_eqToHom_of_inv
    (u := (restrictFunctor (shapeMap (side t)) X Y).mapIso ((W.between hX hY).mapIso u))
    (exists_map_eq_eqToHom (W.between_comp_side hX hY t) h
      ((heq_id_iff h).1 (fixesSquare_iff.1 hu t)))
  obtain ⟨h₂, e₂⟩ := (hG t).2
  refine ⟨h₁.trans h₂, ((restrictFunctor (shapeMap (side t)) X Y).map_comp _ _).trans ?_⟩
  exact (congrArg₂ (· ≫ ·) e₁ e₂).trans (eqToHom_trans _ _)

/-- The modifications between the transformations of two functors of centered bimodule categories
that are identities on the sides are those of transformations, each of exactly one. -/
theorem existsUnique_map_eq {F G : M ⟶ N}
    {γ : (W.between hX hY).obj ((centeredPlaneHomFunctor M N).obj F) ⟶
      (W.between hX hY).obj ((centeredPlaneHomFunctor M N).obj G)}
    (hγ : ∀ t, ∃ h, (restrictFunctor (shapeMap (side t)) X Y).map γ = eqToHom h) :
    ∃! t : F ⟶ G, (W.between hX hY).map ((centeredPlaneHomFunctor M N).map t) = γ := by
  obtain ⟨u, rfl⟩ := (W.between hX hY).map_surjective γ
  have hu : PlaneHom.FixesSquare u := fixesSquare_iff.2 fun t =>
    (heq_id_iff (sideFunctor_centeredPlaneHom F G t)).2
      (map_eq_eqToHom_of_exists (W.between_comp_side hX hY t) _ (hγ t))
  obtain ⟨t, ht⟩ := (centeredPlaneHomFunctor_map_bijective F G).2 ⟨u, hu⟩
  refine ⟨t, congrArg (W.between hX hY).map (congrArg Subtype.val ht), fun t' h => ?_⟩
  exact (centeredPlaneHomFunctor_map_bijective F G).1
    (Subtype.ext (((W.between hX hY).map_injective h).trans (congrArg Subtype.val ht).symm))

end PlaneDiagrams

end PrTensor
