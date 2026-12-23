import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.SimplicialSet.UnitSquare
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveZeroVertex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Category.ULift

/-!
# Commutative squares of a category as squares in its nerve

A commutative square gives a map `Δ¹ × Δ¹ ⟶ N D` with the given corners. Pairs of triangles with
the same `2`-simplices are pushout, or pullback, squares together. Four small squares of abelian
groups are named.
-/

noncomputable section

namespace SSet.NerveSquare

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite ZeroObject

universe u

variable {C : SSet.{u}}

/-- Two pairs of triangles with the same simplices have the same vertices and are pushout squares
together. -/
theorem isPushoutSquare_congr {a x v y a' x' v' y' : C _⦋0⦌} {f : Edge a v} {g : Edge v y}
    {p : Edge a x} {q : Edge x y} {d : Edge a y} {f' : Edge a' v'} {g' : Edge v' y'}
    {p' : Edge a' x'} {q' : Edge x' y'} {d' : Edge a' y'} {τ₁ : Edge.CompStruct f g d}
    {τ₂ : Edge.CompStruct p q d} {σ₁ : Edge.CompStruct f' g' d'} {σ₂ : Edge.CompStruct p' q' d'}
    (h₁ : τ₁.simplex = σ₁.simplex) (h₂ : τ₂.simplex = σ₂.simplex) :
    x = x' ∧ v = v' ∧ (IsPushoutSquare τ₁ τ₂ ↔ IsPushoutSquare σ₁ σ₂) := by
  have hf : f.edge = f'.edge := by rw [← τ₁.d₂, h₁, σ₁.d₂]
  have hg : g.edge = g'.edge := by rw [← τ₁.d₀, h₁, σ₁.d₀]
  have hp : p.edge = p'.edge := by rw [← τ₂.d₂, h₂, σ₂.d₂]
  have hq : q.edge = q'.edge := by rw [← τ₂.d₀, h₂, σ₂.d₀]
  have hd : d.edge = d'.edge := by rw [← τ₁.d₁, h₁, σ₁.d₁]
  obtain rfl : a = a' := by rw [← f.src_eq, hf, f'.src_eq]
  obtain rfl : v = v' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl : x = x' := by rw [← p.tgt_eq, hp, p'.tgt_eq]
  obtain rfl : y = y' := by rw [← g.tgt_eq, hg, g'.tgt_eq]
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hg
  obtain rfl := Edge.ext hp
  obtain rfl := Edge.ext hq
  obtain rfl := Edge.ext hd
  obtain rfl := Edge.CompStruct.ext h₁
  obtain rfl := Edge.CompStruct.ext h₂
  exact ⟨rfl, rfl, Iff.rfl⟩

/-- Two pairs of triangles with the same simplices are pullback squares together. -/
theorem isPullbackSquare_congr {a x v y a' x' v' y' : C _⦋0⦌} {f : Edge a v} {g : Edge v y}
    {p : Edge a x} {q : Edge x y} {d : Edge a y} {f' : Edge a' v'} {g' : Edge v' y'}
    {p' : Edge a' x'} {q' : Edge x' y'} {d' : Edge a' y'} {τ₁ : Edge.CompStruct f g d}
    {τ₂ : Edge.CompStruct p q d} {σ₁ : Edge.CompStruct f' g' d'} {σ₂ : Edge.CompStruct p' q' d'}
    (h₁ : τ₁.simplex = σ₁.simplex) (h₂ : τ₂.simplex = σ₂.simplex) :
    IsPullbackSquare τ₁ τ₂ ↔ IsPullbackSquare σ₁ σ₂ := by
  have hf : f.edge = f'.edge := by rw [← τ₁.d₂, h₁, σ₁.d₂]
  have hg : g.edge = g'.edge := by rw [← τ₁.d₀, h₁, σ₁.d₀]
  have hp : p.edge = p'.edge := by rw [← τ₂.d₂, h₂, σ₂.d₂]
  have hq : q.edge = q'.edge := by rw [← τ₂.d₀, h₂, σ₂.d₀]
  have hd : d.edge = d'.edge := by rw [← τ₁.d₁, h₁, σ₁.d₁]
  obtain rfl : a = a' := by rw [← f.src_eq, hf, f'.src_eq]
  obtain rfl : v = v' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl : x = x' := by rw [← p.tgt_eq, hp, p'.tgt_eq]
  obtain rfl : y = y' := by rw [← g.tgt_eq, hg, g'.tgt_eq]
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hg
  obtain rfl := Edge.ext hp
  obtain rfl := Edge.ext hq
  obtain rfl := Edge.ext hd
  obtain rfl := Edge.CompStruct.ext h₁
  obtain rfl := Edge.CompStruct.ext h₂
  exact Iff.rfl

variable {D : Type u} [SmallCategory D]

/-- The functor of a commutative square, the first variable running from left to right. -/
def squareDiagram {X U V Y : D} (t : X ⟶ U) (l : X ⟶ V) (r : U ⟶ Y) (b : V ⟶ Y)
    (w : t ≫ r = l ≫ b) : ULift.{u} (Fin 2) × ULift.{u} (Fin 2) ⥤ D :=
  Functor.prod (Monotone.functor (f := ULift.down) fun _ _ h ↦ h)
      (Monotone.functor (f := ULift.down) fun _ _ h ↦ h) ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁
      (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ l) (G := ComposableArrows.mk₁ r) t b
        w.symm))

/-- The map `Δ¹ × Δ¹ ⟶ N D` of a commutative square. -/
def squareMap {X U V Y : D} (t : X ⟶ U) (l : X ⟶ V) (r : U ⟶ Y) (b : V ⟶ Y)
    (w : t ≫ r = l ≫ b) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve D where
  app n := ↾fun p ↦ Functor.prod' ((stdSimplex.isoNerve.{u} 1).hom.app n p.1)
    ((stdSimplex.isoNerve.{u} 1).hom.app n p.2) ⋙ squareDiagram t l r b w
  naturality _ _ _ := rfl

/-- The vertex of `Fun(Δ¹ × Δ¹, N D)` of a commutative square. -/
def square {X U V Y : D} (t : X ⟶ U) (l : X ⟶ V) (r : U ⟶ Y) (b : V ⟶ Y)
    (w : t ≫ r = l ≫ b) : ((ihom (Δ[1] ⊗ Δ[1])).obj (nerve D)) _⦋0⦌ :=
  diagramVertex (squareMap t l r b w)

variable {X U V Y : D} {t : X ⟶ U} {l : X ⟶ V} {r : U ⟶ Y} {b : V ⟶ Y} (w : t ≫ r = l ≫ b)

/-- The corners of `squareMap`. -/
theorem squareMap_app_unitSquareVertex :
    (squareMap t l r b w).app _ (unitSquareVertex 0 0) = nerveEquiv.symm X ∧
      (squareMap t l r b w).app _ (unitSquareVertex 1 0) = nerveEquiv.symm U ∧
      (squareMap t l r b w).app _ (unitSquareVertex 0 1) = nerveEquiv.symm V ∧
      (squareMap t l r b w).app _ (unitSquareVertex 1 1) = nerveEquiv.symm Y := by
  exact ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl,
    ComposableArrows.ext₀ rfl⟩

/-- The triangle of two composable morphisms in the nerve, over any edge for their composite. -/
def composableTriangle {a b c : D} (f : a ⟶ b) (g : b ⟶ c) :
    Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk (f ≫ g)) :=
  Edge.CompStruct.mk (ComposableArrows.mk₂ f g) (nerve.δ₂_mk₂_eq _ _) (nerve.δ₀_mk₂_eq _ _)
    (nerve.δ₁_mk₂_eq _ _)

/-! ### Squares of abelian groups -/

/-- The category of abelian groups (`ℤ`-modules), as a small category in universe `1`. -/
abbrev AbCat : Type 1 := AsSmall.{1} (ModuleCat.{0} ℤ)

/-- The equivalence `ModuleCat ℤ ⥤ AbCat`. -/
abbrev toAb : ModuleCat.{0} ℤ ⥤ AbCat := (AsSmall.equiv : ModuleCat.{0} ℤ ≌ AbCat).functor

/-- The group `ℤ`. -/
abbrev intObj : AbCat := toAb.obj (ModuleCat.of ℤ ℤ)

/-- The zero group. -/
abbrev zeroObj : AbCat := toAb.obj 0

/-- The map `ℤ → 0`. -/
abbrev intToZero : intObj ⟶ zeroObj := toAb.map 0

/-- The map `0 → ℤ`. -/
abbrev zeroToInt : zeroObj ⟶ intObj := toAb.map 0

/-- The zero group is a zero object. -/
theorem isZero_zeroObj : IsZero zeroObj :=
  IsZero.of_full_of_faithful_of_isZero (AsSmall.equiv : ModuleCat.{0} ℤ ≌ AbCat).inverse _
    (isZero_zero (ModuleCat.{0} ℤ))

/-- The square `ℤ → 0, 0 → 0`. -/
theorem toZero_comm : intToZero ≫ 𝟙 zeroObj = intToZero ≫ 𝟙 zeroObj := rfl

/-- The mirror of that square. -/
theorem fromZero_comm : 𝟙 zeroObj ≫ zeroToInt = 𝟙 zeroObj ≫ zeroToInt := rfl

/-- The square `ℤ = ℤ` over `0 = 0`. -/
theorem id_top_comm : 𝟙 intObj ≫ intToZero = intToZero ≫ 𝟙 zeroObj := by simp

/-- The transpose of that square. -/
theorem id_left_comm : intToZero ≫ 𝟙 zeroObj = 𝟙 intObj ≫ intToZero := by simp

end SSet.NerveSquare
