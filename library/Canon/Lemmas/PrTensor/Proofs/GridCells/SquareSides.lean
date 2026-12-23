import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.MapPaths
import Canon.Lemmas.PrTensor.Proofs.GridCells.Squares

/-!
# Grids and maps on the sides of a square

The maps to a square that pick a point in one direction and are isomorphisms in the other one factor
through its four sides, and so do the grids whose chains in one direction are constant.
Transformations and modifications that are identities over the four sides are identities over all
such maps.

## Main results

* `PrTensor.exists_side_eq`: grids on the sides of a square.
* `PrTensor.isSide_side`, `PrTensor.exists_eq_comp_side`: the sides are the four sides.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Diagrams
open PrTensor.AlgebraPoints (IsSide shapeMap)

namespace PrTensor

/-- A square has positive length in both directions. -/
theorem squareShape_ne (i : Fin 2) : squareShape i ≠ ⦋0⦌ := fun h =>
  one_ne_zero (congrArg SimplexCategory.len h)

/-- A grid in a square that is constant in one direction lies on a side. -/
theorem exists_side_eq {s : (NDelta.over.{u} squareShape) _⦋0⦌} {i : Fin 2}
    (h : ∀ a b, gridChain s i a = gridChain s i b) :
    ∃ (p : Fin 2) (s' : (NDelta.over.{u} (sideShape i)) _⦋0⦌),
      (shapeMap (side (i, p))).app _ s' = s := by
  obtain ⟨r, x, rfl⟩ := exists_gridVertex_eq s
  obtain ⟨p, hp⟩ : ∃ p : Fin 2, (SimplexCategory.δ (n := 0) p).toOrderHom 0 = x i 0 := by
    have : ∀ c : Fin 2, ∃ p : Fin 2, (SimplexCategory.δ (n := 0) p).toOrderHom 0 = c := by decide
    exact this _
  have hx (a) : (SimplexCategory.δ (n := 0) p).toOrderHom 0 = x i a := hp.trans (h 0 a)
  match i, hx with
  | 0, hx =>
    refine ⟨p, gridVertex (I := sideShape 0) (r := r) fun j => match j with
      | 0 => ⟨fun _ => (0 : Fin 1), fun _ _ _ => le_rfl⟩
      | 1 => x 1, (shapeMap_gridVertex _ _).trans (congrArg gridVertex (funext fun j => ?_))⟩
    match j with
    | 0 => exact OrderHom.ext _ _ (funext hx)
    | 1 => rfl
  | 1, hx =>
    refine ⟨p, gridVertex (I := sideShape 1) (r := r) fun j => match j with
      | 0 => x 0
      | 1 => ⟨fun _ => (0 : Fin 1), fun _ _ _ => le_rfl⟩,
        (shapeMap_gridVertex _ _).trans (congrArg gridVertex (funext fun j => ?_))⟩
    match j with
    | 0 => rfl
    | 1 => exact OrderHom.ext _ _ (funext hx)

/-- The four sides of a square are sides. -/
theorem isSide_side (t : Fin 2 × Fin 2) : IsSide t.1 (side t) := match t with
  | (0, _) => ⟨rfl, fun i hi => match i with
    | 0 => absurd rfl hi
    | 1 => inferInstanceAs (IsIso (𝟙 (⦋1⦌ : SimplexCategory)))⟩
  | (1, _) => ⟨rfl, fun i hi => match i with
    | 0 => inferInstanceAs (IsIso (𝟙 (⦋1⦌ : SimplexCategory)))
    | 1 => absurd rfl hi⟩

/-- The sides of a square factor through the four sides. -/
theorem exists_eq_comp_side {i : Fin 2} {I : Fin 2 → SimplexCategory} {f : I ⟶ squareShape}
    (hf : IsSide i f) : ∃ (p : Fin 2) (e : I ⟶ sideShape i), e ≫ side (i, p) = f := by
  have key {a : SimplexCategory} (ha : a = ⦋0⦌) (f : a ⟶ ⦋1⦌) :
      ∃ (p : Fin 2) (e : a ⟶ ⦋0⦌), e ≫ SimplexCategory.δ p = f := by
    subst ha
    obtain ⟨p, rfl⟩ := SimplexCategory.exists_eq_const_of_zero f
    fin_cases p
    · exact ⟨1, 𝟙 _, (Category.id_comp _).trans SimplexCategory.δ_one_eq_const⟩
    · exact ⟨0, 𝟙 _, (Category.id_comp _).trans SimplexCategory.δ_zero_eq_const⟩
  obtain ⟨p, e, he⟩ := key hf.1 (f i)
  match i with
  | 0 => exact ⟨p, fun j => match j with
      | 0 => e
      | 1 => f 1, funext fun j => match j with
      | 0 => he
      | 1 => Category.comp_id (f 1)⟩
  | 1 => exact ⟨p, fun j => match j with
      | 0 => f 0
      | 1 => e, funext fun j => match j with
      | 0 => Category.comp_id (f 0)
      | 1 => he⟩

/-- A modification that is an identity over a part of the shape is one over smaller parts. -/
theorem exists_restrictFunctor_comp_eq {K K' K'' : SSet.{u}} {B : Type*} [Bicategory B]
    {X Y : Diagrams K B} {σ τ : X ⟶ Y} {β : σ ⟶ τ} {m : K' ⟶ K}
    (h : ∃ h, (restrictFunctor m X Y).map β = eqToHom h) (q : K'' ⟶ K') :
    ∃ h, (restrictFunctor (q ≫ m) X Y).map β = eqToHom h := by
  obtain ⟨h, hβ⟩ := h
  exact ⟨congrArg (restrictFunctor q _ _).obj h,
    (congrArg (restrictFunctor q _ _).map hβ).trans (eqToHom_map _ _)⟩

/-- A modification that is an identity over the four sides of a square is one over all sides. -/
theorem exists_restrictFunctor_map_eq_of_sides {B : Type*} [Bicategory B]
    {X Y : Diagrams (NDelta.over.{u} squareShape) B} {σ τ : X ⟶ Y} {β : σ ⟶ τ}
    (h : ∀ t, ∃ h, (restrictFunctor (shapeMap (side t)) X Y).map β = eqToHom h) {i : Fin 2}
    {I : Fin 2 → SimplexCategory} {f : I ⟶ squareShape} (hf : IsSide i f) :
    ∃ h, (restrictFunctor (shapeMap f) X Y).map β = eqToHom h := by
  obtain ⟨p, e, rfl⟩ := exists_eq_comp_side hf
  have h' := exists_restrictFunctor_comp_eq (h (i, p)) (shapeMap e)
  rwa [shapeMap_comp] at h'

end PrTensor
