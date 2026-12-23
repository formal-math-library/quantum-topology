import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Canon.Lemmas.Comodule.CoeffSpan
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscBand
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopPrestack
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.WindowFunctor

/-!
# Chains of loops of a subgroup

A map of groups takes chains of bundles of one to chains of bundles of the other.  Poles of the
loops between the bundles are measured in representations, degrees by characters.

## Main definitions

* `SatakeTheory.OneLabel.LoopChain.induce`: the chains of bundles induced along a map of groups.
* `SatakeTheory.OneLabel.LoopChain.hasPoles`: the poles of a loop in a representation.
* `SatakeTheory.OneLabel.LoopChain.hasDegree`: the degree of a loop for a character.
* `SatakeTheory.OneLabel.degreeChains`: the prestack of chains of given degree.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι restrictPointsLift)
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.OneLabel

namespace LoopChain

section Induce

variable {k H L : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] (π : H →ₐc[k] L)

/-- A map of groups takes arcs to arcs. -/
theorem comap_mem_range {R : CommAlgCat.{u} k} {g : LoopGroup k L R}
    (hg : g ∈ (ArcGroup.toLoopGroup k L R).range) :
    Points.comap π g ∈ (ArcGroup.toLoopGroup k H R).range := by
  obtain ⟨a, rfl⟩ := hg
  exact ⟨Points.comap π a, rfl⟩

variable {C : Type v}

/-- The chain of the loops, followed by a map of groups. -/
def mapLoops (P : LoopChain k L C) : LoopChain k H C :=
  ⟨P.base, fun i => Points.comap π (P.loop i)⟩

/-- A map of chains, followed by a map of groups. -/
def mapHom {P Q : LoopChain k L C} (f : Hom P Q) : Hom (mapLoops π P) (mapLoops π Q) where
  change := f.change
  shift := Points.comap π f.shift
  isArc i := by
    have h := comap_mem_range π (f.isArc i)
    rw [map_mul, map_mul, map_inv] at h
    exact h

variable (C) in
/-- **Induced bundles**: the loops of a chain, followed by a map of groups. -/
def induce : overAlgebras k L C ⥤ᵇ overAlgebras k H C where
  toFunctor :=
    { obj := fun P : LoopChain k L C => mapLoops π P
      map := fun f => mapHom π f
      map_id := fun _ => Hom.ext rfl (map_one (Points.comap π))
      map_comp := fun _ _ => Hom.ext rfl (map_mul (Points.comap π) _ _) }
  w := rfl

end Induce

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : Type v}

/-- The matrix coefficients of the loop between two bundles in a representation have no terms of
degree below `-a`. -/
def hasPoles (V : FDComod.{u, u} k H) (a : ℤ) (i j : C) : ObjectProperty (LoopChain k H C) :=
  fun P => ∀ (η : V →ₗ[k] k) (w : V), ∀ n < -a,
    (pointHom (P.between i j) (FDComod.coeffMap V η w)).coeff n = 0

/-- A function takes the loop between two bundles to an invertible power series, times the
variable to the power `-d`. -/
def hasDegree (x : H) (d : ℤ) (i j : C) : ObjectProperty (LoopChain k H C) :=
  fun P => ∃ u : (P.base : Type u)⟦X⟧, IsUnit u ∧ pointHom (P.between i j) x =
    HahnSeries.single (-d) 1 * HahnSeries.ofPowerSeries ℤ P.base u

/-- Characters of a product of points. -/
theorem pointHom_mul_of_isGroupLikeElem {R : Type u} [CommRing R] [Algebra k R] {x : H}
    (hx : IsGroupLikeElem k x) (g g' : Points k H R) :
    pointHom (g * g') x = pointHom g x * pointHom g' x := by
  rw [pointHom_mul, hx.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul]

/-- Maps of chains keep the degree for a character. -/
theorem hasDegree.map {x : H} (hx : IsGroupLikeElem k x) {d : ℤ} {i j : C} {P Q : LoopChain k H C}
    (f : P ⟶ Q) (h : hasDegree x d i j P) : hasDegree x d i j Q := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨w, hw⟩ := (Hom.change f).exists_laurent_single
  have hunit (a : ArcGroup k H Q.base) : IsUnit (pointHom a x) :=
    .of_mul_eq_one (pointHom a⁻¹ x) (by
      rw [← pointHom_mul_of_isGroupLikeElem hx, mul_inv_cancel, pointHom_one, hx.counit_eq_one,
        map_one])
  refine ⟨pointHom (arc f i) x * ((w ^ (-d) : ((Q.base : Type u)⟦X⟧)ˣ) * (Hom.change f).disc u) *
    pointHom (arc f j)⁻¹ x, ((hunit _).mul ((Units.isUnit _).mul (hu.map _))).mul (hunit _), ?_⟩
  have h' : pointHom ((Hom.change f).loops H (P.between i j)) x =
      (Hom.change f).laurent (pointHom (P.between i j) x) := rfl
  have ha (a : ArcGroup k H Q.base) : pointHom (ArcGroup.toLoopGroup k H Q.base a) x =
      HahnSeries.ofPowerSeries ℤ Q.base (pointHom a x) := rfl
  rw [between_eq f, pointHom_mul_of_isGroupLikeElem hx, pointHom_mul_of_isGroupLikeElem hx, h', h,
    map_mul, hw, (Hom.change f).laurent_coe, map_mul, map_mul, map_mul, ha, ha]
  ring

end LoopChain

section Degrees

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L] {x : L}
  (hx : IsGroupLikeElem k x) (d : ℤ) {C D : Type}

/-- The chains for which the loop between two bundles has a given degree for a character. -/
abbrev degreeChains (i j : C) : ClassicalPrestack k :=
  restrictPoints (loopPrestack k L C) (LoopChain.hasDegree x d i j) (LoopChain.hasDegree.map hx)

/-- Some of the bundles of chains of given degree. -/
def restrictDegree (φ : D → C) (i j : D) : (degreeChains hx d (φ i) (φ j)).toBasedCategory ⥤ᵇ
    (degreeChains hx d i j).toBasedCategory :=
  restrictPointsLift ((restrictPointsι _ _ _).comp (LoopChain.restrict φ)) fun P => P.property

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (π : H →ₐc[k] L)

/-- The bundles of another group induced by chains of given degree. -/
def induceDegree (i j : C) : (degreeChains hx d i j).toBasedCategory ⥤ᵇ
    (loopPrestack k H C).toBasedCategory :=
  (restrictPointsι _ _ _).comp (LoopChain.induce π C)

end Degrees

end SatakeTheory.OneLabel
