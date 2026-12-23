import Canon.Lemmas.LanglandsTheory.SegalLocal.CutBundles
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.TurnScalar

/-!
# Units on the line from one to given units

Units on the discs of all nodes have images under maps to parts, and the automorphisms by units go
along these maps.  For a function `t` of the parameters the functions `1 + t (w - 1)` run from one,
where `t` is zero, to the units `w`, where `t` is one.  Around one label they are units as soon as
their value at the label is.

## Main definitions

* `SatakeTheory.SpacedSteps.Hom.mapUnits`: the images of units on the discs.
* `SatakeTheory.DiscUnits.lineUnits`: the units on the line.

## Main results

* `SatakeTheory.SpacedSteps.turn_comp_chain`: automorphisms by units go along maps of chains.
* `SatakeTheory.SpacedSteps.HasValue.isUnit_lineFunction`: the line consists of units.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

theorem mapUnit_mapUnit [IsProper X.hom] {D D' D'' : PuncturedDiscData X} (f : D ⟶ D')
    (g : D' ⟶ D'') (h : D ⟶ D'') (e : f.map ≫ g.map = h.map)
    (u : (functionsFunctor.obj D : Type u)ˣ) : mapUnit g (mapUnit f u) = mapUnit h u := by
  obtain rfl : f ≫ g = h := PuncturedDiscData.Hom.ext e
  refine Units.ext ?_
  change _ = (functionsFunctor.map (f ≫ g)).hom _
  rw [functionsFunctor.map_comp]
  rfl

/-- Functions on the disc around one point are invertible when their value at the point is. -/
theorem isUnit_of_sub_mem [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X}
    (hD : D.punctured = ∅) (hone : D.points.card = 1) {s : (functionsFunctor.obj D : Type u)}
    {c : D.algebra} (hs : s - D.baseHom c ∈ graphsFunctionsIdeal D) (hc : IsUnit c) : IsUnit s := by
  obtain ⟨π, hπ, hu⟩ := LanglandsTheory.exists_retraction_disc hD hone
  have e := (hπ _).2 hs
  rw [map_sub, sub_eq_zero] at e
  exact hu _ ((e.trans (π.commutes c)) ▸ hc)

namespace DiscUnits

variable [IsProper X.hom] {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x}

/-- The functions on the line from one to given units. -/
def lineFunction (v : DiscUnits hx) (t : R) (n : ChainNode ρ) : NodeFunctions x n :=
  1 + (n.disc x).baseHom t * ((v.unit n).val - 1)

theorem map_lineFunction (v : DiscUnits hx) (t : R) {n : ChainNode ρ} {D : PuncturedDiscData X}
    (f : n.disc x ⟶ D) : (functionsFunctor.map f).hom (v.lineFunction t n) =
      1 + D.baseHom (f.map.hom t) * ((mapUnit f (v.unit n)).val - 1) := by
  rw [lineFunction, map_add, map_one, map_mul, map_sub, map_one,
    PuncturedDiscData.functionsFunctor_baseHom]
  rfl

theorem map_lineFunction_of_le (v : DiscUnits hx) (t : R) {n n' : ChainNode ρ} (h : n ≤ n') :
    (functionsFunctor.map (ChainNode.discHom hx h)).hom (v.lineFunction t n) =
      v.lineFunction t n' :=
  (v.map_lineFunction t _).trans (by
    rw [v.map_unit h]
    rfl)

theorem lineFunction_sub (v : DiscUnits hx) (t c : R) (n : ChainNode ρ) :
    v.lineFunction t n - (n.disc x).baseHom (1 + t * (c - 1) : R) =
      (n.disc x).baseHom t * ((v.unit n).val - (n.disc x).baseHom c) := by
  have e : (n.disc x).baseHom (1 + t * (c - 1) : R) =
      1 + (n.disc x).baseHom t * ((n.disc x).baseHom c - 1) :=
    (map_add (n.disc x).baseHom _ _).trans (congrArg₂ (· + ·) (map_one _)
      ((map_mul (n.disc x).baseHom _ _).trans (congrArg (_ * ·)
        ((map_sub (n.disc x).baseHom _ _).trans (congrArg (_ - ·) (map_one _))))))
  rw [e, lineFunction]
  ring

/-- **The units on the line from one to given units.** -/
def lineUnits (v : DiscUnits hx) (t : R) (h : ∀ n, IsUnit (v.lineFunction t n)) : DiscUnits hx where
  unit n := (h n).unit
  map_unit hn := Units.ext (v.map_lineFunction_of_le t hn)

end DiscUnits

namespace SpacedSteps

variable {K : CommAlgCat.{u} k} (p : ChartedPoint K X)

section Units

variable [IsProper X.hom] {A B : SpacedSteps.{u, w} p.value}

/-- **The images of units on the discs** under a map to a part. -/
def Hom.mapUnits (f : A.Hom B) (w : DiscUnits (A.disjoint_points p)) :
    DiscUnits (B.disjoint_points p) where
  unit n := mapUnit (nodeLift f.operation f.map (f.points_eq p) n) (w.unit (n.lift f.operation))
  map_unit {n n'} h := by
    rw [← w.map_unit (ChainNode.lift_monotone f.operation h), mapUnit_mapUnit _ _
        (nodeLift f.operation f.map (f.points_eq p) n ≫ ChainNode.discHom _ h) rfl,
      mapUnit_mapUnit _ _ (nodeLift f.operation f.map (f.points_eq p) n ≫ ChainNode.discHom _ h)]
    exact (Category.id_comp f.map).trans (Category.comp_id f.map).symm

variable (f : A.Hom B) (v : DiscUnits (A.disjoint_points p)) (t : A.algebra)
  (h : ∀ n, IsUnit (v.lineFunction t n))

/-- The line starts at one. -/
theorem Hom.mapUnits_lineUnits_of_eq_zero (ht : f.map.hom t = 0) :
    f.mapUnits p (v.lineUnits t h) = 1 :=
  DiscUnits.ext (funext fun n => Units.ext ((v.map_lineFunction t
    (nodeLift f.operation f.map (f.points_eq p) n)).trans (by
      rw [ht, map_zero, zero_mul, add_zero]
      rfl)))

/-- The line ends at the units. -/
theorem Hom.mapUnits_lineUnits_of_eq_one (ht : f.map.hom t = 1) :
    f.mapUnits p (v.lineUnits t h) = f.mapUnits p v :=
  DiscUnits.ext (funext fun n => Units.ext ((v.map_lineFunction t
    (nodeLift f.operation f.map (f.points_eq p) n)).trans (by
      rw [ht, map_one, one_mul, add_sub_cancel]
      rfl)))

end Units

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {p} {A B : SpacedSteps.{u, w} p.value}

/-- The value of the images of units. -/
theorem HasValue.mapUnits {v : DiscUnits (A.disjoint_points p)} {c : A.algebraˣ}
    (hv : A.HasValue p v c) (f : A.Hom B) :
    B.HasValue p (f.mapUnits p v) (Units.map f.map.hom.toRingHom.toMonoidHom c) := fun n j => by
  let g := nodeLift f.operation f.map (f.points_eq p) n
  have e : (functionsFunctor.map g).hom ((A.functions p).fn (labelMap f.operation j)
      (n.lift f.operation)) = (B.functions p).fn j n :=
    map_coordinateFunctions p.isAffineOpen (A.top_le_points p) (B.top_le_points p) p.isCoordinate
      (A.isSeparatedBy_points p) (B.isSeparatedBy_points p) j n
  have e' : (functionsFunctor.map g).hom ((v.unit (n.lift f.operation)).val -
      ((n.lift f.operation).disc (A.points p)).baseHom (c : A.algebra)) =
      ((f.mapUnits p v).unit n).val - (n.disc (B.points p)).baseHom (f.map.hom (c : A.algebra)) :=
    (map_sub _ _ _).trans (congrArg (_ - ·) (PuncturedDiscData.functionsFunctor_baseHom g _))
  have h := map_dvd (functionsFunctor.map g).hom
    (Ideal.mem_span_singleton.1 (hv (n.lift f.operation) (labelMap f.operation j)))
  rw [e, e'] at h
  exact Ideal.mem_span_singleton.2 h

/-- The value on the line from one to given units. -/
theorem HasValue.lineUnits {v : DiscUnits (A.disjoint_points p)} {c : A.algebraˣ}
    (hv : A.HasValue p v c) {t : A.algebra} (h : ∀ n, IsUnit (v.lineFunction t n)) {c' : A.algebraˣ}
    (hc' : (c' : A.algebra) = 1 + t * (c - 1)) : A.HasValue p (v.lineUnits t h) c' := fun n j => by
  have e := v.lineFunction_sub t c n
  rw [← hc'] at e
  exact e ▸ Ideal.mul_mem_left _ _ (hv n j)

/-- **The line from one to given units around one label consists of units** as soon as its value
does. -/
theorem HasValue.isUnit_lineFunction {v : DiscUnits (A.disjoint_points p)} {c : A.algebraˣ}
    (hv : A.HasValue p v c) {j : Label A.operation} (hj : ∀ i, i = j) {t : A.algebra}
    (ht : IsUnit (1 + t * (c - 1))) (n : ChainNode A.operation) : IsUnit (v.lineFunction t n) := by
  let N := LanglandsTheory.aroundAll n ∅
  have hN : (N.disc (A.points p)).punctured = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun q hq =>
    ((ChainNode.mem_pointsAt _).1 hq).elim fun _ h => h.1.elim
  have hone : (N.disc (A.points p)).points = {A.points p j} := by
    refine Finset.ext fun q => (ChainNode.mem_pointsAt _).trans (Iff.trans ⟨?_, fun hq =>
      ⟨j, trivial, hq.symm⟩⟩ Finset.mem_singleton.symm)
    rintro ⟨i, -, rfl⟩
    exact congrArg (A.points p) (hj i)
  have e := graphsFunctionsIdeal_eq_span_coordinate hN (congrArg Finset.card hone)
    (hone.ge (Finset.mem_singleton_self _)) p.isAffineOpen (A.top_le_points p j)
    (le_preimage_discCurvePoint (le_preimage_of_mem_disc (A.top_le_points p) N)) p.isCoordinate
  have h : v.lineFunction t N - (N.disc (A.points p)).baseHom (1 + t * (c - 1) : A.algebra) ∈
      graphsFunctionsIdeal (N.disc (A.points p)) := by
    rw [v.lineFunction_sub t c N, e]
    exact Ideal.mul_mem_left _ _ (hv N j)
  have hu := (isUnit_of_sub_mem hN (congrArg Finset.card hone) h ht).map
    (functionsFunctor.map (ChainNode.discHom (A.disjoint_points p) (LanglandsTheory.cut_le n))).hom
  rwa [v.map_lineFunction_of_le] at hu

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- **Automorphisms by units on the discs** go along maps of chains. -/
theorem turn_comp_chain (f : A.Hom B) (w : DiscUnits (A.disjoint_points p)) :
    ChainPoint.Hom.comp (turn p T l w) (f.chain p T l) =
      ChainPoint.Hom.comp (f.chain p T l) (turn p T l (f.mapUnits p w)) := by
  have e : ∀ n : ChainNode A.operation, (A.units p).unit n (n.lift (𝟙 A.operation)) = 1 := fun n =>
    A.unit_eq_one p (by rw [ChainNode.lift_id])
  refine (NodeUnits.hom_comp_of_eq T l (Category.id_comp _) (Category.id_comp _)
    (w.carries (A.units p)) (f.carries_one p) ((f.carries_one p).mul_unit (f.mapUnits p w))
      fun n => ?_).trans (NodeUnits.hom_comp_of_eq T l (Category.comp_id _) (Category.comp_id _)
    (f.carries_one p) ((f.mapUnits p w).carries (B.units p))
      ((f.carries_one p).mul_unit (f.mapUnits p w)) fun n => ?_).symm
  · refine (one_mul _).trans (Eq.trans (congrArg (mapUnit
      (nodeLift f.operation f.map (f.points_eq p) n)) (Eq.symm ?_)) (mul_one _).symm)
    exact (congrArg (· * w.unit (n.lift f.operation)) ((congrArg _ (e _)).trans
      (map_one _))).trans (one_mul _)
  · refine congrArg (· * (f.mapUnits p w).unit n) (Eq.symm ?_)
    refine (congrArg _ ((mul_one _).trans ((congrArg _ (A.unit_eq_one p ?_)).trans
      (map_one _)))).trans (map_one _)
    rw [ChainNode.lift_id]

end SpacedSteps

end SatakeTheory
