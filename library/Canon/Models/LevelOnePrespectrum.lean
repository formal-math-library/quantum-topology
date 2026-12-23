import Canon.AlgebraicTopology.Spectrum.Diagram.DayConvolution
import Canon.Models.BoolWordPrespectrum

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace LevelOnePrespectrum

open scoped Canon.Models.BoolWordPrespectrum

open Canon.Models.BoolWordPrespectrum

/-- The `D`-spectrum over the word sphere with a point in every level and the trivial action. -/
def point : DiagramSpectrum sphere where
  X := (Functor.const _).obj PUnit
  σ _ _ := ↾fun _ => PUnit.unit
  σ_naturality_left _ _ := rfl
  σ_naturality_right _ {_} {_} _ := rfl
  unit _ := rfl
  assoc _ _ _ := rfl

/-- The levels of `levelOne`: in level `n` the booleans `b` with `b = true` unless `n = 1`. -/
def levelOneSpace : Discrete ℕ ⥤ Type where
  obj n := {b : Bool // n.as ≠ 1 → b = true}
  map f := ↾fun b => ⟨b.1, fun h => b.2 (by have := f.1.1; omega)⟩

/-- The action on `levelOne`: a word of length `e` keeps `b` when `e = 0` and sends it to
`true` otherwise. -/
def levelOneAction (d e : Discrete ℕ) :
    levelOneSpace.obj d ⊗ sphere.obj e ⟶ levelOneSpace.obj (d ⊗ e) :=
  ↾fun p => (⟨if e.as = 0 then p.1.1 else true, fun h => by
    split_ifs with he
    · exact p.1.2 (by change d.as + e.as ≠ 1 at h; omega)
    · rfl⟩ : {b : Bool // d.as + e.as ≠ 1 → b = true})

/-- The `D`-spectrum over the word sphere with one point in every level except level `1`, which
has two (`true` and `false`); nonempty words send every point to `true`. -/
def levelOne : DiagramSpectrum sphere where
  X := levelOneSpace
  σ := levelOneAction
  σ_naturality_left _ _ := rfl
  σ_naturality_right d e e' g := by
    obtain ⟨e⟩ := e
    obtain ⟨e'⟩ := e'
    obtain rfl : e = e' := Discrete.eq_of_hom g
    rfl
  unit _ := by
    ext ⟨b, u⟩
    refine Subtype.ext ?_
    change (if (𝟙_ (Discrete ℕ)).as = 0 then b.1 else true) = b.1
    exact if_pos rfl
  assoc d e f := by
    ext ⟨⟨b, a⟩, c⟩
    refine Subtype.ext ?_
    change (if f.as = 0 then (if e.as = 0 then b.1 else true) else true) =
      if e.as + f.as = 0 then b.1 else true
    split_ifs <;> first | rfl | omega

/-- The map `point ⟶ levelOne` choosing `true` in every level. -/
def incl : point ⟶ levelOne where
  hom := { app _ := ↾fun _ => ⟨true, fun _ => rfl⟩ }
  comm _ e := by
    ext ⟨u, w⟩
    refine Subtype.ext ?_
    change true = if e.as = 0 then true else true
    exact (ite_self true).symm

/-- The inclusion `N → N`, `n ↦ 2n`: a strong monoidal functor whose image is the even levels. -/
def doubling : Discrete ℕ ⥤ Discrete ℕ :=
  Discrete.addMonoidalFunctor
    { toFun := fun n => 2 * n, map_zero' := rfl, map_add' := fun a b => Nat.mul_add 2 a b }

/-- The weak equivalences of `Type` taken to be the bijections (the isomorphisms). -/
abbrev bijectiveWeakEquivalences : HomotopicalAlgebra.CategoryWithWeakEquivalences Type :=
  ⟨MorphismProperty.isomorphisms Type⟩

/-- The fibrations of `Type` taken to be the surjections. -/
abbrev surjectiveFibrations : HomotopicalAlgebra.CategoryWithFibrations Type :=
  ⟨fun _ _ f => Function.Surjective f⟩

end LevelOnePrespectrum
