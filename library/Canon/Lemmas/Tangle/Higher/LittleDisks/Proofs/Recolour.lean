import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Theories

/-!
# Change of colours

Configurations of coloured points are functorial in the space of colours, and the configurations of
one coloured point at the origin are natural in it.

## Main definitions

* `TangleGeneral.DimensionZero.Coloured.recolour f`, `TangleGeneral.DimensionZero.recolour f d`: the
  configurations with their colours changed by a continuous map.
* `TangleGeneral.DimensionZero.colourVertex a`: a colour as a vertex of the space of colours.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
  HigherCat
open TangleGeneral.Local
open Canon (TopologicalSimplex)

noncomputable section

namespace TangleGeneral.DimensionZero

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d q m : ℕ}
  {K K' : Fin d → SimplexCategory}

namespace Coloured

open Classical in
/-- The configuration with its colours changed by a continuous map. -/
def recolour (f : C(X, Y)) (σ : Coloured X K q) : Coloured Y K q where
  points := σ.points.image fun a => (f.comp a.1, a.2)
  eq_of_toFun_eq a₁ h₁ b₁ h₂ t h := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    rw [σ.eq_of_toFun_eq a ha b hb t h]
  lt_of_cell_lt a₁ h₁ b₁ h₂ i h t := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h₂
    exact σ.lt_of_cell_lt a ha b hb i h t

/-- The curves of the configuration with changed colours. -/
theorem mem_recolour {f : C(X, Y)} {σ : Coloured X K q}
    {b : C(TopologicalSimplex q, Y) × (Curve d q × DeltaN.Cell K)} :
    b ∈ (σ.recolour f).points ↔ ∃ u, f.comp u = b.1 ∧ (u, b.2) ∈ σ.points := by
  classical
  simp only [recolour, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.1, rfl, ha⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨_, h, Prod.ext hu rfl⟩

/-- Changes of colours respect pullbacks. -/
theorem pull_recolour (f : C(X, Y)) (x : Fin (m + 1) → TopologicalSimplex q)
    (σ : Coloured X K q) : (σ.recolour f).pull x = (σ.pull x).recolour f := by
  refine Coloured.ext (Finset.ext fun b => ?_)
  simp only [mem_pull, mem_recolour]
  constructor
  · rintro ⟨a, ⟨u, hu, h⟩, rfl⟩
    exact ⟨colourPull x u, congrArg (colourPull x) hu, _, h, rfl⟩
  · rintro ⟨u, hu, a, h, e⟩
    obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    exact ⟨(f.comp a.1, a.2), ⟨a.1, rfl, h⟩, Prod.ext hu e⟩

/-- Changes of colours respect relabellings. -/
theorem recolour_reindex (f : C(X, Y)) (g : K' ⟶ K) (σ : Coloured X K q) :
    (σ.reindex g).recolour f = (σ.recolour f).reindex g := by
  refine Coloured.ext (Finset.ext fun b => ?_)
  simp only [mem_reindex, mem_recolour]
  exact ⟨fun ⟨u, hu, p, hp, he⟩ => ⟨p, ⟨u, hu, hp⟩, he⟩,
    fun ⟨p, ⟨u, hu, hp⟩, he⟩ => ⟨u, hu, p, hp, he⟩⟩

/-- The configuration of one curve with its colour changed. -/
theorem recolour_single (f : C(X, Y)) (u : C(TopologicalSimplex q, X)) (c : Curve d q)
    (p : DeltaN.Cell K) : (single u c p).recolour f = single (f.comp u) c p := by
  classical
  exact Coloured.ext (Finset.image_singleton _ _)

end Coloured

variable (d) in
/-- The map of configurations of points that changes the colours by a continuous map. -/
def recolour (f : C(X, Y)) : coloured X d ⟶ coloured Y d where
  app K :=
    { app := fun _ => TypeCat.ofHom (Coloured.recolour f)
      naturality := fun _ _ _ => by
        ext σ : 3
        exact (Coloured.pull_recolour f _ σ).symm }
  naturality _ _ g := by
    ext L σ : 4
    exact Coloured.recolour_reindex f g.unop σ

/-- The empty configurations stay empty. -/
theorem emptyColoured_recolour (f : C(X, Y)) :
    emptyColoured X d ≫ recolour d f = emptyColoured Y d := by
  ext K L : 3
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  classical
  exact Coloured.ext (Finset.image_empty _)

/-- A colour as a vertex of the space of colours. -/
def colourVertex (a : X) : (colourSpace X) _⦋0⦌ :=
  ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm (.const _ a)

/-- The point at the origin with a given colour, with its colour changed. -/
theorem insertAt_colouredPointMap_recolour (f : C(X, Y)) (a : X) :
    insertAt (representable.{0} (cellIndex d d)) (colourVertex a) ≫ colouredPointMap X d ≫
        recolour d f =
      insertAt (representable.{0} (cellIndex d d)) (colourVertex (f a)) ≫
        colouredPointMap Y d := by
  ext K L : 3
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  refine (Coloured.recolour_reindex f _ _).trans (congrArg (Coloured.reindex _) ?_)
  exact Coloured.recolour_single f _ _ _

end TangleGeneral.DimensionZero
