/-
The characters of pairs of a disc or triangle of a surface and one of the torus.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassTwist
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Triangles

/-!
# Characters of pairs

Let a map of the surface to the circle be given, and a map of the surface with a torus in the place
of a disc that is the same on the circles of the surface and trivial on those of the torus.  Over a
long neck the character of a pair of a disc or triangle of the surface and one of the torus is that
of its first part, since the edges are on these circles.

## Main results

* `RefinedNotions.SignedNaturality.productMap_pair`: the values of the maps.
* `RefinedNotions.SignedNaturality.disc_classTwist_pair`,
  `RefinedNotions.SignedNaturality.triangle_classTwist_pair`: the characters.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

namespace EdgeSigns

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d d' : ℕ}
  {a : Fin d → Circle → S} {a' : Fin d' → Circle → S'} {W : C(S, Circle)} {W' : C(S', Circle)}
  {A : Set (Fin d → Circle → S)} {A' : Set (Fin d' → Circle → S')} {b : Bool} {s t : ℝ}
  {p q : SymmetricProductSpace S d} {p' q' : SymmetricProductSpace S' d'}
  {Q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → Prop}
  {Q' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d') → Prop}

/-- The signs of two edges along which the maps to the circle have the same values. -/
theorem edgeSign_edgeMap_congr (h : IsEdge Q (torus (range ∘ a)) b s t p q)
    (h' : IsEdge Q' (torus (range ∘ a')) b s t p' q') (ha : a ∈ A ↔ a' ∈ A')
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : Q u)
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d')} (hu' : Q' u')
    (huu : ∀ y, ClassExistence.productMap W' (u' (arc b s t y)) =
      ClassExistence.productMap W (u (arc b s t y))) :
    edgeSign h' (edgeMap W' A' a') (Quot.mk _ ⟨u', hu'⟩) =
      edgeSign h (edgeMap W A a) (Quot.mk _ ⟨u, hu⟩) := by
  by_cases hA : a ∈ A
  · rw [edgeMap, edgeMap, if_pos hA, if_pos (ha.1 hA)]
    exact congrArg (rootSign · s t) (ContinuousMap.ext huu)
  · rw [edgeSign_edgeMap_of_notMem h hA, edgeSign_edgeMap_of_notMem h' (mt ha.2 hA)]

end EdgeSigns

open EdgeSigns

/-- The value on old points at which the two maps agree and a new point at which the new map is
trivial. -/
theorem productMap_gluePoint {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {c : BoundaryCoordinates X 1} {d : ℕ} {W : C(X, Circle)} {W' : C(ModelSurface c, Circle)}
    {p : ModelSurface c} (hp : W' p = 1) {x : SymmetricProductSpace X d}
    (hx : ∀ a ∈ points x, W' (oldMap c a) = W a) :
    ClassExistence.productMap W' (gluePoint (oldMap c) (x, p)) = ClassExistence.productMap W x := by
  show ((points (gluePoint (oldMap c) (x, p))).map W').prod = ((points x).map W).prod
  rw [points_gluePoint, Multiset.map_cons, Multiset.prod_cons, hp, one_mul, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl hx)

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  {W : C(D.Surface, Circle)}
  {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)}
  (hW : ∀ x ∈ circleUnion D, W' (oldMap c x) = W x)
  (hW' : ∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1)
  {A : Set (Fin D.d → Circle → D.Surface)}
  {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
    (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)}
  (hA : ∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A')
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)}

include h hW hW'

section Maps

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : IsPairDisc Θ u e u')

include hu

/-- **The maps to the circle on a pair** have the same value where it is on a torus of the model. -/
theorem productMap_pair {i : Fin 3} {z : closedBall (0 : ℂ) 1}
    (hz : u' z ∈ torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)) :
    ClassExistence.productMap W' (u' z) = ClassExistence.productMap W (u z) := by
  obtain ⟨hx, he⟩ := (h.pair_mem_torus_iff hu i z).1 hz
  rw [hu.apply, (h.apply_of_mem_torus hx (h.mem_crossNbhd (hu.mem_source z))).2]
  refine productMap_gluePoint (hW' i _ he) fun a ha => ?_
  obtain ⟨q, hq, hx⟩ := hx
  obtain ⟨k, rfl⟩ := mem_points_mk.1 (hx ▸ ha)
  exact hW _ (mem_iUnion₂.2 ⟨i, k, hq k⟩)

include hA

/-- **The character of a pair of discs** is that of its first part. -/
theorem disc_classTwist_pair {i j : Fin 3} {x y : D.Generator i j}
    {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    (hD : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 u)
    (hD' : IsWhitneyDisk (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 u') :
    (classTwist W' A').disc (x := x') (x' := y') (Quot.mk _ ⟨u', hD'⟩) =
      (classTwist W A).disc (x := x) (x' := y) (Quot.mk _ ⟨u, hD⟩) :=
  congrArg₂ (· * ·)
    (edgeSign_edgeMap_congr (isEdge_disc true) (isEdge_disc true) (hA i) hD hD' fun r =>
      productMap_pair h hW hW' hu ((isEdge_disc true).mem u' hD' r))
    (edgeSign_edgeMap_congr (isEdge_disc false) (isEdge_disc false) (hA j) hD hD' fun r =>
      productMap_pair h hW hW' hu ((isEdge_disc false).mem u' hD' r))

/-- **The character of a pair of triangles** is that of its first part. -/
theorem triangle_classTwist_pair {i j l : Fin 3} {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator j l}
    {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i l}
    (hT : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)
    (hT' : IsWhitneyTriangle
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l)) x'.1 y'.1 v'.1
      u') :
    (classTwist W' A').triangle (x := x') (y := y') (v := v') (Quot.mk _ ⟨u', hT'⟩) =
      (classTwist W A).triangle (x := x) (y := y) (v := v) (Quot.mk _ ⟨u, hT⟩) :=
  congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (edgeSign_edgeMap_congr isEdge_triangle_right isEdge_triangle_right (hA i) hT hT' fun r =>
      productMap_pair h hW hW' hu (isEdge_triangle_right.mem u' hT' r))
    (edgeSign_edgeMap_congr isEdge_triangle_lower isEdge_triangle_lower (hA j) hT hT' fun r =>
      productMap_pair h hW hW' hu (isEdge_triangle_lower.mem u' hT' r)))
    (edgeSign_edgeMap_congr isEdge_triangle_upper isEdge_triangle_upper (hA l) hT hT' fun r =>
      productMap_pair h hW hW' hu (isEdge_triangle_upper.mem u' hT' r))

end Maps

variable {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2}
  {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1}
  {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2}
  {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
  {τ : Weighted.Triangle (D.curve 0) (D.curve 1) (D.curve 2) K x y v}
  {τ' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) K' x' y' v'}
  (hu : IsPairDisc Θ τ.2.1 e τ'.2.1)

include hA hu

/-- So it is for pairs of rigid triangles. -/
theorem triangle_classTwist_eq_of_pair :
    (classTwist W' A').triangle (x := x') (y := y') (v := v') τ'.1.1 =
      (classTwist W A).triangle (x := x) (y := y) (v := v) τ.1.1 :=
  (congrArg _ τ'.2.2.choose_spec.1.symm).trans ((triangle_classTwist_pair h hW hW' hA hu
    τ.2.2.choose τ'.2.2.choose).trans (congrArg _ τ.2.2.choose_spec.1))

/-- **The signs of pairs of triangles** for twisted rules are those for the rules. -/
theorem twist_triangle_eq_of_pair {σ : SignRule D.Surface D.d}
    {σ' : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
      (modelMultiDiagram D c hc hdis T.isTorusSystem).d} {s : ℤ}
    (hs : σ'.triangle τ' = s * σ.triangle τ) :
    (σ'.twist (classTwist W' A')).triangle τ' = s * (σ.twist (classTwist W A)).triangle τ :=
  (congrArg₂ (fun (a : ℤˣ) b => (a : ℤ) * b)
    (triangle_classTwist_eq_of_pair h hW hW' hA hu) hs).trans (mul_left_comm _ _ _)

end RefinedNotions.SignedNaturality
