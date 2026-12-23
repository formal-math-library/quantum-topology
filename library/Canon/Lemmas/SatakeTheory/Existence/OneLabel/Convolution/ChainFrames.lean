import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ClassLoops

/-!
# Frames of a bundle of a chain

A coordinate on the disc of a chain and a frame of one of its bundles move along morphisms of
chains, and on the right by coordinates and frames of the trivial bundle.

## Main definitions and results

* `SatakeTheory.OneLabel.DiscFrame`: the frames, with the changes `DiscFrame.move`.
* `SatakeTheory.OneLabel.LoopChain.framesAt`: the functor of the frames of a bundle.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped PowerSeries

namespace SatakeTheory.OneLabel

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- A coordinate with a frame of a bundle on the disc. -/
@[ext]
structure DiscFrame (R : CommAlgCat.{u} k) where
  /-- The coordinate. -/
  factor : (R : Type u)⟦X⟧ˣ
  /-- The frame. -/
  arc : ArcGroup k H R

variable {k H} {R S T : CommAlgCat.{u} k}

namespace DiscFrame

instance : One (DiscFrame k H R) := ⟨⟨1, 1⟩⟩

/-- The image of a frame under a map of discs with a change of the frame. -/
def along (c : DiscChange R S) (s : DiscFrame k H S) (t : DiscFrame k H R) : DiscFrame k H S where
  factor := s.factor * Units.map c.disc t.factor
  arc := s.arc * c.arcs H t.arc

theorem along_one (c : DiscChange R S) (s : DiscFrame k H S) : along c s 1 = s :=
  DiscFrame.ext ((congrArg (s.factor * ·) (map_one _)).trans (mul_one _))
    ((congrArg (s.arc * ·) (map_one _)).trans (mul_one _))

theorem id_along (s : DiscFrame k H R) : along (DiscChange.id R) 1 s = s :=
  DiscFrame.ext (one_mul _) (one_mul _)

theorem along_along (c : DiscChange R S) (d : DiscChange S T) (r : DiscFrame k H T)
    (s : DiscFrame k H S) (t : DiscFrame k H R) :
    along d r (along c s t) = along (c.comp d) (along d r s) t :=
  DiscFrame.ext ((congrArg (r.factor * ·) (map_mul _ _ _)).trans (mul_assoc _ _ _).symm)
    ((congrArg (r.arc * ·) (map_mul _ _ _)).trans (mul_assoc _ _ _).symm)

/-- The image of a frame under the map of discs of a frame over a map of algebras. -/
def move (φ : R ⟶ S) (s : DiscFrame k H S) (t : DiscFrame k H R) : DiscFrame k H S :=
  along (DiscChange.ofUnit φ s.factor) s t

theorem move_one (φ : R ⟶ S) (s : DiscFrame k H S) : move φ s 1 = s :=
  along_one _ s

theorem one_move (s : DiscFrame k H R) : move (𝟙 R) 1 s = s :=
  (congrArg (along · 1 s) DiscChange.ofUnit_id_one).trans (id_along s)

/-- Two changes in a row. -/
theorem move_move (φ : R ⟶ S) (ψ : S ⟶ T) (r : DiscFrame k H T) (s : DiscFrame k H S)
    (t : DiscFrame k H R) : move ψ r (move φ s t) = move (φ ≫ ψ) (move ψ r s) t := by
  refine (along_along _ _ r s t).trans (congrArg (along · _ t) (DiscChange.ext_factor rfl ?_))
  rw [DiscChange.factor_comp, DiscChange.factor_ofUnit, DiscChange.factor_ofUnit,
    DiscChange.factor_ofUnit]
  rfl

end DiscFrame

namespace LoopChain

open DiscFrame (move move_move one_move)

variable {C : Type v} (i : C)

/-- The change of the frame of a bundle along a morphism of chains. -/
def frameOf {P Q : LoopChain k H C} (f : P ⟶ Q) : DiscFrame k H Q.base :=
  ⟨(Hom.change f).factor, arc f i⟩

theorem frameOf_id (P : LoopChain k H C) : frameOf i (𝟙 P) = 1 :=
  DiscFrame.ext DiscChange.factor_id (arc_id i)

theorem frameOf_comp {P Q R : LoopChain k H C} (f : P ⟶ Q) (g : Q ⟶ R) :
    frameOf i (f ≫ g) = move (Hom.change g).base (frameOf i g) (frameOf i f) := by
  have h : Hom.change g = DiscChange.ofUnit (Hom.change g).base (Hom.change g).factor :=
    DiscChange.ext_factor rfl (DiscChange.factor_ofUnit _ _).symm
  refine Eq.trans ?_ (congrArg (DiscFrame.along · (frameOf i g) (frameOf i f)) h)
  exact DiscFrame.ext (DiscChange.factor_comp _ _) (arc_comp f g i)

variable (k H) in
/-- **The frames of a bundle of chains.** -/
def framesAt : LoopChain k H C ⥤ Type u where
  obj P := DiscFrame k H P.base
  map f := ↾move (Hom.change f).base (frameOf i f)
  map_id P := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change move (𝟙 P.base) (frameOf i (𝟙 P)) s = s
    rw [frameOf_id, one_move]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change move ((Hom.change f).base ≫ (Hom.change g).base) (frameOf i (f ≫ g)) s =
      move (Hom.change g).base (frameOf i g) (move (Hom.change f).base (frameOf i f) s)
    rw [frameOf_comp, move_move]

end LoopChain

end SatakeTheory.OneLabel

end
