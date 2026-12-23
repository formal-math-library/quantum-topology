import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains

/-!
# Jets of frames of the bundles of framed chains

The jets of given orders of the frames of the bundles of framed chains move along their morphisms.

## Main definitions

* `SatakeTheory.OneLabel.arcJet`: the jet of an arc.
* `SatakeTheory.OneLabel.FramedChain.jets`: the functor of the jets.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The jet of an arc. -/
@[reducible]
def arcJet {R : CommAlgCat.{u} k} (m : ℕ) : ArcGroup k H R →* Points k H (TruncatedDisc R m) :=
  pointsMap k H (TruncatedDisc.ofSeries.restrictScalars k)

/-- Jets of arcs over another algebra. -/
theorem arcJet_arcs {R S : CommAlgCat.{u} k} (m : ℕ) (φ : R ⟶ S) (a : ArcGroup k H R) :
    arcJet m ((DiscChange.ofUnit φ 1).arcs H a) =
      pointsMap k H (TruncatedDisc.map φ.hom) (arcJet m a) := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  refine ((DiscChange.ofUnit φ 1).ofSeries_disc _).trans ?_
  rw [DiscChange.factor_ofUnit, Units.val_one, map_one, TruncatedDisc.rescale_one]
  rfl

namespace FramedChain

variable {n : ℕ} {P Q R : FramedChain k H n} (f : P ⟶ Q) (g : Q ⟶ R)

/-- The change of the frame of a bundle. -/
def arc (i : Fin n) : ArcGroup k H Q.base :=
  (Hom.isArc f i).choose

theorem toLoopGroup_arc (i : Fin n) : ArcGroup.toLoopGroup k H Q.base (arc f i) =
    (Q.loop i)⁻¹ * (DiscChange.ofUnit (Hom.base f) 1).loops H (P.loop i) :=
  (Hom.isArc f i).choose_spec

theorem eq_arc {i : Fin n} {a : ArcGroup k H Q.base} (h : ArcGroup.toLoopGroup k H Q.base a =
    (Q.loop i)⁻¹ * (DiscChange.ofUnit (Hom.base f) 1).loops H (P.loop i)) : arc f i = a := by
  have h' := (toLoopGroup_arc f i).trans h.symm
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => HahnSeries.ofPowerSeries_injective
    (congrArg (fun u : LoopGroup k H Q.base => (Units.val u).ofConv x) h')))

theorem arc_id (i : Fin n) : arc (𝟙 P) i = 1 :=
  eq_arc _ (by
    change _ = (P.loop i)⁻¹ * (DiscChange.ofUnit (𝟙 P.base) 1).loops H (P.loop i)
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id, inv_mul_cancel, map_one])

theorem arc_comp (i : Fin n) :
    arc (f ≫ g) i = arc g i * (DiscChange.ofUnit (Hom.base g) 1).arcs H (arc f i) :=
  eq_arc _ (by
    change _ = (R.loop i)⁻¹ * (DiscChange.ofUnit (Hom.base f ≫ Hom.base g) 1).loops H (P.loop i)
    rw [DiscChange.ofUnit_comp_one, DiscChange.loops_comp, map_mul, ← DiscChange.loops_toLoopGroup,
      toLoopGroup_arc, toLoopGroup_arc, map_mul, map_inv]
    group)

variable (k H) in
/-- **The jets of frames** of the bundles of framed chains. -/
def jets (m : Fin n → ℕ) : FramedChain k H n ⥤ Type u where
  obj P := ∀ i, Points k H (TruncatedDisc P.base (m i))
  map f := ↾fun s i => arcJet (m i) (arc f i) * pointsMap k H (TruncatedDisc.map (Hom.base f).hom) (s i)
  map_id P := by
    refine ConcreteCategory.hom_ext _ _ fun s => funext fun i => ?_
    change arcJet _ (arc (𝟙 P) i) * pointsMap k H (TruncatedDisc.map (AlgHom.id k _)) (s i) = s i
    rw [arc_id, map_one, one_mul]
    exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => TruncatedDisc.map_id _))
  map_comp {P Q R} f g := by
    refine ConcreteCategory.hom_ext _ _ fun s => funext fun i => ?_
    change arcJet _ (arc (f ≫ g) i) * pointsMap k H (TruncatedDisc.map
      ((Hom.base g).hom.comp (Hom.base f).hom)) (s i) = arcJet _ (arc g i) * pointsMap k H
        (TruncatedDisc.map (Hom.base g).hom) (arcJet _ (arc f i) * pointsMap k H
          (TruncatedDisc.map (Hom.base f).hom) (s i))
    rw [arc_comp, map_mul, map_mul, mul_assoc, arcJet_arcs]
    refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
    exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => TruncatedDisc.map_comp _ _ _))

end FramedChain

end SatakeTheory.OneLabel

end
