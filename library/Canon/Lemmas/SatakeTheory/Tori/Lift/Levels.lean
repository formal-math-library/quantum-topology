import Canon.InfinityCat.CommutativeModules
import Canon.FieldTheoryResults.ConcreteTwoCategory
import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# A fibred category over a chain of the base

The base change of a functor `π : D ⥤ O` to a chain `c` of `O` is graded by the positions of the
chain.  If `π` is fibred, every object has a pullback to each lower level, universal among the
arrows to the object from there.  The nerve of the base change is the fibre product of nerves.

## Main definitions and results

* `SatakeTheory.LevelCategory c π`: the base change.
* `SatakeTheory.LevelCategory.exists_pull`, `SatakeTheory.LevelCategory.existsUnique_comp_eq`: the
  pullbacks and their universal property.
* `SatakeTheory.LevelCategory.toPairs`, `SatakeTheory.LevelCategory.ofPairs`: the comparison with
  the fibre product of nerves.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite FieldTheoryResults
  InfinityCat

namespace SatakeTheory

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {n : ℕ}

/-- The base change of a functor to a chain of the base. -/
abbrev LevelCategory (c : ComposableArrows O n) (π : D ⥤ O) : Type u :=
  StrictPullback c π

namespace LevelCategory

variable {c : ComposableArrows O n} {π : D ⥤ O}

/-- An arrow of the base change lies over an arrow of the chain. -/
instance isHomLift {x y : LevelCategory c π} (f : x ⟶ y) : π.IsHomLift (c.map f.fst) f.snd :=
  IsHomLift.of_fac' π _ _ x.eq.symm y.eq.symm (by
    have := f.w
    rw [← cancel_epi (eqToHom x.eq), ← f.w]
    simp)

/-- An arrow of the base change from one of `D`. -/
def homMk {x y : LevelCategory c π} (h : x.fst ≤ y.fst) (φ : x.snd ⟶ y.snd)
    [hφ : π.IsHomLift (c.map (homOfLE h)) φ] : x ⟶ y where
  fst := homOfLE h
  snd := φ
  w := by
    rw [IsHomLift.fac' π (c.map (homOfLE h)) φ]
    simp

/-- Arrows of the base change go up. -/
theorem fst_le {x y : LevelCategory c π} (f : x ⟶ y) : x.fst ≤ y.fst :=
  leOfHom f.fst

/-- A cartesian arrow is universal among the arrows to its target from levels up to that of its
source. -/
theorem existsUnique_comp_eq [π.IsFibered] {x y : LevelCategory c π} (v : y ⟶ x)
    [hv : π.IsCartesian (c.map v.fst) v.snd] {z : LevelCategory c π} (g : z ⟶ x)
    (hz : z.fst ≤ y.fst) : ∃! k : z ⟶ y, k ≫ v = g := by
  obtain ⟨χ, ⟨hχ, hχv⟩, huniq⟩ := Functor.IsStronglyCartesian.universal_property π (c.map v.fst)
    v.snd (c.map (homOfLE hz)) (c.map g.fst)
    ((congrArg c.map (Subsingleton.elim _ _)).trans (c.map_comp _ _)) g.snd
  refine ⟨homMk hz χ, StrictPullback.hom_ext (Subsingleton.elim _ _) hχv,
    fun k hk => StrictPullback.hom_ext (Subsingleton.elim _ _) (huniq _ ⟨?_, ?_⟩)⟩
  · rw [Subsingleton.elim (homOfLE hz) k.fst]
    infer_instance
  · exact congrArg StrictPullback.Hom.snd hk

/-- Every object has a pullback to each lower level. -/
theorem exists_pull [π.IsFibered] (x : LevelCategory c π) {i : Fin (n + 1)} (hi : i ≤ x.fst) :
    ∃ (y : LevelCategory c π) (v : y ⟶ x), y.fst = i ∧ π.IsCartesian (c.map v.fst) v.snd := by
  obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian π x.eq.symm (c.map (homOfLE hi))
  let y : LevelCategory c π := ⟨i, b, (IsHomLift.domain_eq π (c.map (homOfLE hi)) φ).symm⟩
  exact ⟨y, homMk (x := y) hi φ, rfl, hφ⟩

section Nerve

variable (c π)

/-- The positions along a chain of the base change, as a simplex. -/
def toSimplex : nerve (LevelCategory c π) ⟶ Δ[n] where
  app m := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k => ((x : ComposableArrows (LevelCategory c π) m.unop.len).obj k).fst, fun _ _ h =>
      leOfHom ((x : ComposableArrows (LevelCategory c π) m.unop.len).map (homOfLE h)).fst⟩)
  naturality _ _ _ := rfl

/-- The map of simplicial sets of a chain of the base. -/
abbrev chainMap : (Δ[n] : SSet.{u}) ⟶ nerve O :=
  SSet.yonedaEquiv.symm c

/-- The positions and the objects of `D` have the same image. -/
theorem toSimplex_comp_chainMap :
    toSimplex c π ≫ chainMap c = nerveMap (StrictPullback.π₂ c π) ≫ nerveMap π :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (fun F => (x : ComposableArrows (LevelCategory c π) m.unop.len) ⋙ F)
      (StrictPullback.π₁_comp_eq (F := c) (G := π))

/-- The nerve of the base change maps to the fibre product of nerves. -/
def toPairs : nerve (LevelCategory c π) ⟶
    (matchedPairs (chainMap c) (nerveMap π) : SSet.{u}) :=
  Subcomplex.lift (lift (toSimplex c π) (nerveMap (StrictPullback.π₂ c π))) (by
    rintro m - ⟨x, rfl⟩
    exact congrArg (fun F => (x : ComposableArrows (LevelCategory c π) m.unop.len) ⋙ F)
      (StrictPullback.π₁_comp_eq (F := c) (G := π)))

/-- A simplex of the fibre product of nerves is a chain of the base change. -/
def ofPairs : (matchedPairs (chainMap c) (nerveMap π) : SSet.{u}) ⟶
    nerve (LevelCategory c π) where
  app m := ↾fun z => StrictPullback.lift (stdSimplex.asOrderHom z.1.1).monotone.functor
    (z.1.2 : ComposableArrows D m.unop.len) z.2
  naturality _ _ _ := rfl

/-- The fibre product of nerves is a retract of the nerve of the base change. -/
theorem ofPairs_toPairs : ofPairs c π ≫ toPairs c π = 𝟙 _ := by
  refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
  exact Prod.ext (stdSimplex.ext _ _ fun _ => rfl) rfl

end Nerve

end LevelCategory

end SatakeTheory
