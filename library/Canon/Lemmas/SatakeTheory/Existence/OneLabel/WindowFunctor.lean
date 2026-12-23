import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetTower
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopChain

/-!
# Chains of modifications at one point and windows

The loop between two bundles of a chain changes by arcs and by the change of the coordinate.  So
chains for which it has level `N` have points in the quotient of the lattice ambient by the jets of
every order from `2 * N` on.

## Main definitions

* `SatakeTheory.OneLabel.LoopChain.between`: the loop between two bundles.
* `SatakeTheory.OneLabel.LoopChain.toWindow`: the functor to the quotient, with
  `toWindow_truncateQuotient` and `toWindow_includeQuotient` for other orders and levels.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry LanglandsStatement DerivedGeometry

namespace SatakeTheory.OneLabel.LoopChain

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : Type v}

/-- The loop between two bundles of a chain. -/
def between (P : LoopChain k H C) (i j : C) : LoopGroup k H P.base :=
  (P.loop i)⁻¹ * P.loop j

variable {P Q R : LoopChain k H C} (f : P ⟶ Q) (g : Q ⟶ R)

/-- The change of a frame over the disc. -/
def arc (i : C) : ArcGroup k H Q.base :=
  (Hom.isArc f i).choose

theorem toLoopGroup_arc (i : C) : ArcGroup.toLoopGroup k H Q.base (arc f i) =
    (Q.loop i)⁻¹ * Hom.shift f * (Hom.change f).loops H (P.loop i) :=
  (Hom.isArc f i).choose_spec

theorem eq_arc {i : C} {a : ArcGroup k H Q.base} (h : ArcGroup.toLoopGroup k H Q.base a =
    (Q.loop i)⁻¹ * Hom.shift f * (Hom.change f).loops H (P.loop i)) : arc f i = a := by
  have h' := (toLoopGroup_arc f i).trans h.symm
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x =>
    HahnSeries.ofPowerSeries_injective
      (congrArg (fun u : LoopGroup k H Q.base => (Units.val u).ofConv x) h')))

theorem arc_id (i : C) : arc (𝟙 P) i = 1 :=
  eq_arc _ (by
    rw [map_one]
    exact (inv_mul_cancel (P.loop i)).symm.trans (congrArg (· * P.loop i) (mul_one _).symm))

theorem arc_comp (i : C) : arc (f ≫ g) i = arc g i * (Hom.change g).arcs H (arc f i) :=
  eq_arc _ (by
    rw [map_mul, ← DiscChange.loops_toLoopGroup, toLoopGroup_arc, toLoopGroup_arc, map_mul, map_mul,
      map_inv]
    refine Eq.trans ?_ (congrArg (fun s => (R.loop i)⁻¹ * s *
      (Hom.change g).loops H ((Hom.change f).loops H (P.loop i)))
      (rfl : Hom.shift g * (Hom.change g).loops H (Hom.shift f) = _))
    group)

theorem between_eq (i j : C) : Q.between i j = ArcGroup.toLoopGroup k H Q.base (arc f i) *
    (Hom.change f).loops H (P.between i j) * ArcGroup.toLoopGroup k H Q.base (arc f j)⁻¹ := by
  rw [map_inv, toLoopGroup_arc, toLoopGroup_arc, between, between, map_mul, map_inv]
  group

variable (ρ : MatrixRealisation k H) (N : ℕ) (i j : C)

/-- The loop between two bundles has a given level. -/
def hasLevel : ObjectProperty (LoopChain k H C) := fun P => HasLevel ρ N (P.between i j)

variable {ρ N i j}

include f in
theorem hasLevel.map (h : hasLevel ρ N i j P) : hasLevel ρ N i j Q := by
  rw [hasLevel, between_eq f]
  exact HasLevel.mul_loops_mul _ _ h _

variable (ρ N i j)

theorem hasLevel_le_succ : hasLevel (k := k) ρ N i j ≤ hasLevel ρ (N + 1) i j :=
  fun _ h => HasLevel.succ h

/-- **The functor from chains to the quotient of the lattice ambient by the jets.** -/
def toWindow {m : ℕ} (hm : 2 * N ≤ m) : (hasLevel (k := k) (H := H) ρ N i j).FullSubcategory ⥤
    ActedFunctor.QuotientPoint (jetsOnWindows ρ N hm) where
  obj P := ⟨P.obj.base, loopPointOver P.property⟩
  map {P Q} f := ⟨(Hom.change f.hom).base, (Hom.change f.hom).jet m (arc f.hom i), by
    refine (congrArg (fun g => (ρ.discJetPoints N).act _ g _)
      (DiscChange.truncate_jet _ hm _)).trans
        ((discJetPoints_act_loopPointOver (Hom.change f.hom) (arc f.hom i) P.property
          (arc f.hom j)⁻¹).trans ?_)
    congr 1
    exact (between_eq f.hom i j).symm⟩
  map_id P := ActedFunctor.QuotientPoint.Hom.ext rfl <|
    (congrArg ((DiscChange.id P.obj.base).jet m) (arc_id i)).trans DiscChange.jet_id
  map_comp f g := ActedFunctor.QuotientPoint.Hom.ext rfl <|
    (congrArg (((Hom.change f.hom).comp (Hom.change g.hom)).jet m)
      (arc_comp f.hom g.hom i)).trans (DiscChange.jet_comp _ _ _ _)

/-- The functors to the quotients by jets of different orders. -/
theorem toWindow_truncateQuotient {m n : ℕ} (hm : 2 * N ≤ m) (h : m ≤ n) :
    toWindow (k := k) (H := H) ρ N i j (hm.trans h) ⋙ (truncateQuotient ρ N hm h).toFunctor =
      toWindow ρ N i j hm :=
  ActedFunctor.QuotientPoint.functor_ext (fun _ => rfl) (fun _ => HEq.rfl)
    fun _ => heq_of_eq (DiscChange.truncate_jet _ h _)

/-- The functors to the quotients of one level and the next. -/
theorem toWindow_includeQuotient {m : ℕ} (hm : 2 * (N + 1) ≤ m) :
    toWindow (k := k) (H := H) ρ N i j (m := m) (by omega) ⋙ (includeQuotient ρ N hm).toFunctor =
      ObjectProperty.ιOfLE (hasLevel_le_succ ρ N i j) ⋙ toWindow ρ (N + 1) i j hm :=
  ActedFunctor.QuotientPoint.functor_ext
    (fun P => congrArg (ActedFunctor.QuotientPoint.mk _)
      (loopPointOver_ambientInclusion P.property))
    (fun _ => HEq.rfl) fun _ => HEq.rfl

end SatakeTheory.OneLabel.LoopChain

end
