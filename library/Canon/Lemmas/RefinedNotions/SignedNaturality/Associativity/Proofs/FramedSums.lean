/-
Lemmas only: the signs of the configurations of rectangles in four frames, at all corners.
-/
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.EndLaws
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FramedTurns
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.FramedClasses
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.Units
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.AtCorners
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.AtTops
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.Proofs.Necks
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Proofs.LowerSign
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Proofs.UpperSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.OrientationDoubleTurn
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedBreakings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Associativity.LowerValue

/-!
# Class sums at all corners

One system of normalised orientations orients the rectangles of a plumbed family in each of four
frames, and the signs of the turns between these depend on the corners by parities alone.  So the
rigid rectangles have one value, with which the configurations over every class of index zero add
up to zero, next to signs of the parities of the corners (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Theorem 8.16, with signs).

## Main definitions

* `RefinedNotions.SignedNaturality.rectangleValue`: the value of a rigid rectangle.

## Main results

* `RefinedNotions.SignedNaturality.IsNormalisedSystem.hasEndSigns`: the signs of the ends of a class.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation (IsSignSystem)
open FloerTheory FloerTheory.SignedRectangles FloerTheory.RectangleSigns FloerTheory.InfinityPrime
open FloerTheory.TriangleLevels (isUnit_diskSign_of_isRegularPath)
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (SignFunction IsNormalised IsTriangleSignSystem isTamedPath_of_isPath endParity
  triangleOrientationSign)
open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {M : MultiDiagram 4}
  (F : FramedQuadruple (d := M.d) (torus (range ∘ M.curve 0))
    (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)) (torus (range ∘ M.curve 3)))
  (sgn : (Fin 4 → Fin M.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps M.d) → RectangleBorder M.d hH → ℤ)

/-- The value of a rigid rectangle: its sign in the frame itself above the height a fifth, and
below it that in the turned frame, with minus the sign of the turn. -/
def rectangleValue (Jr : RectangleFields M.Surface M.d)
    (x : M.Generator 0 1) (y : M.Generator 1 2) (z : M.Generator 2 3) (v : M.Generator 0 3) :
    Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y z v → ℤ :=
  topValue (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr
    (fun x y z v => frameOrientation Jr F sgn x.1 y.1 z.1 v.1 0)
    (fun x y z v => frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1)
    (fun x y z v => -turnSign F sgn x.1 y.1 z.1 v.1) x y z v

/-- The sign beside a disc at the second corner. -/
def secondSign (x : M.Generator 0 1) : ℤ := (-1) ^ (endParity (F.abc.ab.angle x.1)).val

/-- The sign beside a disc at the third corner. -/
def thirdSign (x : M.Generator 0 1) (y : M.Generator 1 2) : ℤ :=
  (-1) ^ (endParity (F.abc.ab.angle x.1) + endParity (F.abc.bc.angle y.1) + M.d).val

/-- The sign beside two triangles at the lower neck, for the sign `μ` of this neck. -/
def neckSign (μ : ℤ) (z : M.Generator 2 3) : ℤ :=
  μ * (-1) ^ (M.d * endParity (F.acd.bc.angle z.1)).val

variable {F sgn} (Δ : MultiAnalyticData M) [Fact (1 ≤ (4 : ℝ≥0∞))]
  {s : (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d}
  {t : (Fin M.d → ℝ) → (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d}

/-- **The corners of a rigid rectangle** have odd parity together. -/
theorem sum_endParity_of_rigid {i j l o : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P c))
    {ς : Fin 4 → ℝ → ℝ} {Jr : RectangleFields M.Surface M.d}
    (hJr : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς Jr)
    {G : FramedQuadruple (d := M.d) (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) (torus (range ∘ M.curve o))} (hG : G.ExtendsLocally)
    {x : M.Generator i j} {y : M.Generator j l} {z : M.Generator l o} {v : M.Generator i o}
    {R : M.RectClass x y z v}
    (hR : Polygon.IsRectangleClassIndex (M.curve i) (M.curve j) (M.curve l) (M.curve o) R (-1))
    {q : ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
    (hq : q ∈ rectangleModuli Jr R) :
    endParity (G.abc.ab.angle x.1) + endParity (G.abc.bc.angle y.1) +
      endParity (G.acd.bc.angle z.1) + endParity (G.acd.ac.angle v.1) = 1 := by
  obtain ⟨N, e, he⟩ := Δ.exists_isStripTarget
  by_cases h5 : 1 / 5 < q.1
  · obtain ⟨m, hm⟩ := exists_levels_of_high Δ hij hjl hlo hio hP hJr (he i j hij) hG hR hq h5
    exact sum_endParity_of_index (k := m) (by unfold FarFloer.Signs.levelSum at hm; omega)
  · have hm := levels_classShift_of_low Δ hij hjl hlo hio hP hJr (he i j hij) hG hR hq (not_lt.1 h5)
    exact sum_endParity_of_index (k := G.classShift x.1 y.1 z.1 v.1 (-1))
      (by unfold FarFloer.Signs.levelSum at hm; omega)

/-- **The ends of a disc of a regular path** have odd parity together. -/
theorem endParity_add_of_disc {J : Fin 4 → Fin 4 → M.PathOn}
    (hpath : ∀ a b (h : a < b), Δ.IsRegularPath 4 a b h.ne (J a b)) (hs : IsSignSystem s)
    (hins : IsNormalised s) {a b : Fin 4} (hab : a < b)
    {G : Orientation.FramedTori (d := M.d) (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b))}
    (hG : G.ExtendsLocally) {x x' : M.Generator a b}
    (D : Degeneration.Disc (M.curve a) (M.curve b) (J a b) x x') :
    endParity (G.angle x.1) + endParity (G.angle x'.1) = 1 := by
  have h := FarFloer.Signs.even_one_add_levels_of_diskSign_ne_zero (pathSystem Δ hs hins hab.ne hG)
    hG (fun _ hJ => isTamedPath_of_isPath hJ)
    (isUnit_diskSign_of_isRegularPath Δ hab.ne (hpath a b hab) (by norm_num) (by norm_num)
      (pathSystem Δ hs hins hab.ne hG) D).ne_zero
  have h' := (ZMod.intCast_eq_zero_iff_even).2 h
  push_cast at h'
  have h₂ : (2 : ZMod 2) = 0 := rfl
  change (FarFloer.Signs.levelSum G x.1 : ZMod 2) + (FarFloer.Signs.levelSum G x'.1 : ZMod 2) = 1
  linear_combination h' - h₂

/-- A disc of index one of a regular path is regular. -/
theorem isRegularDisc_of_mem {J : Fin 4 → Fin 4 → M.PathOn}
    (hpath : ∀ a b (h : a < b), Δ.IsRegularPath 4 a b h.ne (J a b)) {a b : Fin 4} (hab : a < b)
    {x x' : M.Generator a b} (A : Degeneration.Disc (M.curve a) (M.curve b) (J a b) x x')
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin M.d → ℂ) (J a b) (torus (range ∘ M.curve a))
      (torus (range ∘ M.curve b)) x.1 x'.1 A.1.1) :
    TR.IsRegularDisc 4 (J a b) (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b)) x.1 x'.1
      u := by
  obtain ⟨-, hW, -, hhol⟩ := id hu
  exact (hpath a b hab).regular (hpath a b hab).path x x' u ⟨hW, hhol⟩
    (M.exists_ne_of_index_one hab.ne A.1.2 hu)

omit [Fact (1 ≤ (4 : ℝ≥0∞))] in
/-- The half turned orbit of a disc of index one. -/
theorem disc_halfTurn {a b : Fin 4} (hab : a ≠ b) {P : M.PathOn} {x x' : M.Generator a b}
    (A : Degeneration.Disc (M.curve a) (M.curve b) P x x') :
    IsMaslovIndex (range ∘ M.curve b) (range ∘ M.curve a) (Duality.classEquiv A.1.1) 1 ∧
      Duality.halfTurn '' A.2.1 ∈ unparametrizedModuli 𝓘(ℝ, Fin M.d → ℂ) (fun r => P (1 - r))
        (torus (range ∘ M.curve b)) (torus (range ∘ M.curve a)) x'.1 x.1
        (Duality.classEquiv A.1.1) :=
  ⟨(Duality.hasClassMaslovIndex_classEquiv_iff
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (M.isCurveFamily_curve a)
      (M.isCurveFamily_curve b) (M.pair a b hab).crosses _ 1).2 A.1.2,
    (Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin M.d → ℂ) (J := P)).symm.subset
      (mem_image_of_mem _ A.2.2)⟩

namespace IsNormalisedSystem

variable (h : IsNormalisedSystem s t sgn) (hins : IsNormalised s) (hF : F.ExtendsLocally)
  {J : Fin 4 → Fin 4 → M.PathOn}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hpath : ∀ a b (h : a < b), Δ.IsRegularPath 4 a b h.ne (J a b))
  {n : ℕ} {e : SymmetricProductSpace M.Surface M.d → EuclideanSpace ℝ (Fin n)}
  (hemb : Topology.IsEmbedding e)
  {Jr : RectangleFields M.Surface M.d} {ς : Fin 4 → ℝ → ℝ}
  (hJr : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric ![J 0 1, J 1 2, J 2 3, J 0 3] ς Jr)
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}

include h hins in
/-- **Two turns of a rigid rectangle** above the height a fifth. -/
theorem rigidRectangleSign_twice {i j l o : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P c))
    {ς : Fin 4 → ℝ → ℝ} {Jr : RectangleFields M.Surface M.d}
    (hJr : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς Jr)
    {G : FramedQuadruple (d := M.d) (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) (torus (range ∘ M.curve o))} (hG : G.ExtendsLocally)
    {x : M.Generator i j} {y : M.Generator j l} {z : M.Generator l o} {v : M.Generator i o}
    {R : M.RectClass x y z v}
    (hR : Polygon.IsRectangleClassIndex (M.curve i) (M.curve j) (M.curve l) (M.curve o) R (-1))
    {q : ℝ × C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
    (hq : q ∈ rectangleModuli Jr R) (h5 : 1 / 5 < q.1) :
    rigidRectangleSign (M.curve l) (M.curve o) (M.curve i) (M.curve j)
        (turnedFamily (turnedFamily Jr)) (rectangleOrientation (turnedFamily (turnedFamily Jr))
          G.turned.turned sgn z.1 v.1 x.1 y.1) (turnPair (turnPair q)) =
      turnSign G sgn x.1 y.1 z.1 v.1 * turnSign G.turned sgn y.1 z.1 v.1 x.1 *
        rigidRectangleSign (M.curve i) (M.curve j) (M.curve l) (M.curve o) Jr
          (rectangleOrientation Jr G sgn x.1 y.1 z.1 v.1) q := by
  have : NeZero M.d := ⟨M.d_pos.ne'⟩
  obtain ⟨N, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨ho₀, -, ho₂, -⟩ := isRectangleOrientation_frameOrientation Δ hij hjl hlo hio hP hJr
    (he i j hij) hG h.rectangle R
  exact rigidRectangleSign_doubleTurn_eq Δ hij hjl hlo hio hP hJr
    (isRectangleSpace_high Δ hij hjl hlo hio hP hJr (he i j hij) R)
    (isRectangleSpace_high Δ hlo hio.symm hij hjl.symm
      (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP))
      hJr.turned.turned (he i j hij) (turnClass (turnClass R))) ho₀ ho₂ ⟨hq, h5⟩
    ⟨turnPair_mem (turnPair_mem hq), by rwa [fst_turnPair_twice hq.1]⟩ h5.le
    (isDoubleTurnSign_frameOrientation₀₂ Δ hij hjl hlo hio hP hJr (he i j hij) hG h.rectangle R hR
      (h.isDoubleTurnModelSign x.2 y.2 z.2 v.2 hins _))

include hpath hJ in
/-- **A half turned disc at the first corner** of a quadruple, with the signs of the turns at its
ends. -/
theorem diskSign_reversed {i j l o : Fin 4} (hij : i < j)
    {G : FramedQuadruple (d := M.d) (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) (torus (range ∘ M.curve o))} (hG : G.ExtendsLocally)
    {x x' : M.Generator i j} {y : M.Generator j l} {z : M.Generator l o} {v : M.Generator i o}
    (A : Degeneration.Disc (M.curve i) (M.curve j) (J i j) x x')
    (hrigid : endParity (G.abc.ab.angle x'.1) + endParity (G.abc.bc.angle y.1) +
      endParity (G.acd.bc.angle z.1) + endParity (G.acd.ac.angle v.1) = 1) :
    (pathSystem Δ h.strip hins hij.ne' (G := reversedTori G.abc.ab) hG.1.1.symm).diskSign
        (x := ⟨x'.1, x'.2.2, x'.2.1⟩) (y := ⟨x.1, x.2.2, x.2.1⟩) (fun r => J i j (1 - r))
        (Duality.classEquiv A.1.1) (Duality.halfTurn '' A.2.1) =
      turnSign G sgn x.1 y.1 z.1 v.1 * turnSign G sgn x'.1 y.1 z.1 v.1 *
        (pathSystem Δ h.strip hins hij.ne hG.1.1).diskSign (x := x) (y := x') (J i j) A.1.1
          A.2.1 :=
  have : NeZero M.d := ⟨M.d_pos.ne'⟩
  h.diskSign_halfTurn hins hG y.2 z.2 v.2 hrigid
    (endParity_add_of_disc Δ hpath h.strip hins hij hG.1.1 A)
    (P := {J : M.PathOn | (Δ.pairData i j hij.ne).IsPath J})
    (P' := {J : M.PathOn | (Δ.pairData j i hij.ne').IsPath J})
    (fun _ hJ => isTamedPath_of_isPath hJ) (fun _ hJ => isTamedPath_of_isPath hJ)
    (fun J hJ => isNearlySymmetricPathFor_turnedPaths (P := fun _ => J) (fun _ => hJ) 3)
    (hpath i j hij).path
    (isNearlySymmetricPathFor_turnedPaths (P := fun _ => J i j) (fun _ => hJ i j) 3) A.1.1 A.2.1

include h hF hJ hJr in
/-- **The value of a regular rigid rectangle is a unit.** -/
theorem isUnit_rectangleValue {x : M.Generator 0 1} {y : M.Generator 1 2} {z : M.Generator 2 3}
    {v : M.Generator 0 3}
    (B : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y z v)
    (hB : IsRegularInFrames (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) 4 Jr B.2.1) :
    IsUnit (rectangleValue F sgn Jr x y z v B) := by
  have hio : (0 : Fin 4) ≠ 3 := by decide
  obtain ⟨N, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨ho₀, ho₁, -, -⟩ := isRectangleOrientation_frameOrientation Δ (by decide) (by decide)
    (by decide) hio (P := ![J 0 1, J 1 2, J 2 3, J 0 3]) (fun c => by fin_cases c <;> exact hJ _ _)
    hJr (he 0 1 (by decide)) hF h.rectangle B.1.1
  rw [rectangleValue, topValue]
  split_ifs with h5
  · exact Int.isUnit_iff.2 (ho₀.rigidRectangleSign_eq_one_or B.1.2 ⟨B.2.2, h5⟩ B.2.2
      (hB.1 h5.le).1)
  · have hd := fifth_lt_dualHeight B.2.2.1 (not_lt.1 h5)
    exact (Int.isUnit_iff.2 (turnSign_eq_one_or ..)).neg.mul (Int.isUnit_iff.2
      (ho₁.rigidRectangleSign_eq_one_or (B.1.2.turnClass (M.isCurveFamily_curve 0)
        (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 3) (M.pair 0 1 (by decide)).crosses
        (M.pair 0 3 hio).crosses) ⟨turnPair_mem B.2.2, hd⟩ (turnPair_mem B.2.2) (hB.2 hd.le).1))

include h hins hF hpath in
/-- The signs of the turns at the ends of a disc at the second corner. -/
theorem turnSign_mul_second (x : M.Generator 0 1) {y y' : M.Generator 1 2} (z : M.Generator 2 3)
    (v : M.Generator 0 3) (A : Degeneration.Disc (M.curve 1) (M.curve 2) (J 1 2) y y') :
    turnSign F sgn x.1 y'.1 z.1 v.1 * turnSign F sgn x.1 y.1 z.1 v.1 = secondSign F x := by
  rw [h.turnSign_second x.2 y.2 z.2 v.2 y'.2, add_comm (endParity (F.abc.bc.angle y'.1)),
    endParity_add_of_disc Δ hpath h.strip hins (by decide) hF.1.2.1 A, mul_one, secondSign]

include h hins hF hpath in
/-- The signs of the turns at the ends of a disc at the third corner. -/
theorem turnSign_mul_third (x : M.Generator 0 1) (y : M.Generator 1 2) {z z' : M.Generator 2 3}
    (v : M.Generator 0 3) (A : Degeneration.Disc (M.curve 2) (M.curve 3) (J 2 3) z z') :
    turnSign F sgn x.1 y.1 z'.1 v.1 * turnSign F sgn x.1 y.1 z.1 v.1 *
      (turnSign F.turned sgn y.1 z'.1 v.1 x.1 * turnSign F.turned sgn y.1 z.1 v.1 x.1) =
        thirdSign F x y := by
  have hA := endParity_add_of_disc Δ hpath h.strip hins (by decide) hF.2.1.2.1 A
  rw [h.turnSign_third x.2 y.2 z.2 v.2 z'.2, h.turnSign_second (F := F.turned) y.2 z.2
    ⟨v.2.2, v.2.1⟩ ⟨x.2.2, x.2.1⟩ z'.2, add_comm (endParity (F.acd.bc.angle z'.1)), hA]
  change _ * (-1) ^ (endParity (F.abc.bc.angle y.1) * (endParity (F.acd.bc.angle z'.1) +
    endParity (F.acd.bc.angle z.1))).val = _
  rw [add_comm (endParity (F.acd.bc.angle z'.1)), hA, mul_one, mul_one, thirdSign]
  generalize endParity (F.abc.ab.angle x.1) = p
  generalize endParity (F.abc.bc.angle y.1) = q
  generalize (M.d : ZMod 2) = r
  revert p q r
  decide

section Vertices

include hJ hpath hJr

/-- **The sign beside a disc at the first corner.** -/
theorem hasVertexSign_firstCorner {x x' : M.Generator 0 1} (y : M.Generator 1 2)
    (z : M.Generator 2 3) (v : M.Generator 0 3) (k : M.RectClass x y z v)
    (A : Degeneration.Disc (M.curve 0) (M.curve 1) (J 0 1) x x') (hu : u ∈ A.2.1)
    (B : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x' y z v) :
    (1 / 5 < B.2.1.1 → HasVertexSign (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) true
      x'.1 y.1 z.1 v.1 x.1 B.2.1 u Jr (J 0 1) hemb (rectangleModuli Jr k)
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 0)
      ((pathSystem Δ h.strip hins (by decide) hF.1.1).diskSign (x := x) (y := x') (J 0 1) A.1.1
        A.2.1 * rectangleValue F sgn Jr x' y z v B)) ∧
    (B.2.1.1 ≤ 1 / 5 → HasVertexSign (M.curve 1) (M.curve 2) (M.curve 3) (M.curve 0) false
      y.1 z.1 v.1 x'.1 x.1 (turnPair B.2.1) (Duality.halfTurn u) (turnedFamily Jr)
      (turnedPaths ![J 0 1, J 1 2, J 2 3, J 0 3] 3) hemb
      (rectangleModuli (turnedFamily Jr) (turnClass k))
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1)
      (-turnSign F sgn x.1 y.1 z.1 v.1 *
        ((pathSystem Δ h.strip hins (by decide) hF.1.1).diskSign (x := x) (y := x') (J 0 1) A.1.1
          A.2.1 * rectangleValue F sgn Jr x' y z v B))) := by
  have : NeZero M.d := ⟨M.d_pos.ne'⟩
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have hio : (0 : Fin 4) ≠ 3 := by decide
  obtain ⟨N₀, e₀, he⟩ := Δ.exists_isStripTarget
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J 0 1, J 1 2, J 2 3, J 0 3] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  have hA := disc_halfTurn h01.ne A
  refine ⟨fun h5 => ?_, fun h5 => ?_⟩
  · refine (hasVertexSign_firstEnd Δ hemb h01.ne h12.ne h23.ne hio hP hJr
      (he 0 1 h01.ne) hF h.rectangle h.first h.sgn_rotated h.strip hins hF.1.1 rfl
      (hpath 0 1 h01).path A.1.2 A.2.2 hu (fun _ => isRegularDisc_of_mem Δ hpath h01 A) B.1.2 B.2.2
      h5 k).congr hemb ?_
    rw [rectangleValue, topValue, if_pos h5]
    exact mul_comm _ _
  · refine (hasVertexSign_lastEnd Δ (F := F.turned) hemb h12.ne h23.ne hio.symm h01.ne'
      hP₁ hJr.turned (he 0 1 h01.ne) hF.turned h.rectangle h.last h.strip hins
      (G := reversedTori F.abc.ab) hF.1.1.symm rfl hA.1 hA.2 (mem_image_of_mem _ hu)
      (fun _ => isRegularDisc_reversed fun _ => isRegularDisc_of_mem Δ hpath h01 A)
      (turnPair_mem B.2.2) (fifth_lt_dualHeight B.2.2.1 h5)
      (x := y) (y := z) (z := ⟨v.1, v.2.2, v.2.1⟩) (v := ⟨x'.1, x'.2.2, x'.2.1⟩)
      (w := ⟨x.1, x.2.2, x.2.1⟩) (turnClass k)).congr hemb ?_
    rw [rectangleValue, topValue, if_neg (not_lt.2 h5)]
    have alg : ∀ r t t' a : ℤ, r * (t * t' * a) = -t * (a * (-t' * r)) := fun _ _ _ _ => by ring
    exact (congrArg _ (h.diskSign_reversed Δ hins hJ hpath h01 hF A
      (sum_endParity_of_rigid Δ h01.ne h12.ne h23.ne hio hP hJr hF B.1.2 B.2.2))).trans
      (alg _ _ _ _)

/-- **The sign beside a disc at the second corner.** -/
theorem hasVertexSign_secondCorner (x : M.Generator 0 1) {y y' : M.Generator 1 2}
    (z : M.Generator 2 3) (v : M.Generator 0 3) (k : M.RectClass x y z v)
    (A : Degeneration.Disc (M.curve 1) (M.curve 2) (J 1 2) y y') (hu : u ∈ A.2.1)
    (B : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y' z v) :
    (1 / 5 < B.2.1.1 → HasVertexSign (M.curve 2) (M.curve 3) (M.curve 0) (M.curve 1) false
      z.1 v.1 x.1 y'.1 y.1 (turnPair (turnPair B.2.1)) (Duality.halfTurn u)
      (turnedFamily (turnedFamily Jr))
      (turnedPaths (turnedPaths ![J 0 1, J 1 2, J 2 3, J 0 3]) 3) hemb
      (rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k)))
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 2)
      (-turnSign F.turned sgn y.1 z.1 v.1 x.1 * (-turnSign F sgn x.1 y.1 z.1 v.1 *
        (secondSign F x * ((pathSystem Δ h.strip hins (by decide) hF.1.2.1).diskSign (x := y)
          (y := y') (J 1 2) A.1.1 A.2.1 * rectangleValue F sgn Jr x y' z v B))))) ∧
    (B.2.1.1 ≤ 1 / 5 → HasVertexSign (M.curve 1) (M.curve 2) (M.curve 3) (M.curve 0) true
      y'.1 z.1 v.1 x.1 y.1 (turnPair B.2.1) u (turnedFamily Jr)
      (turnedPaths ![J 0 1, J 1 2, J 2 3, J 0 3] 0) hemb
      (rectangleModuli (turnedFamily Jr) (turnClass k))
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 1)
      (-turnSign F sgn x.1 y.1 z.1 v.1 *
        (secondSign F x * ((pathSystem Δ h.strip hins (by decide) hF.1.2.1).diskSign (x := y)
          (y := y') (J 1 2) A.1.1 A.2.1 * rectangleValue F sgn Jr x y' z v B)))) := by
  have : NeZero M.d := ⟨M.d_pos.ne'⟩
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have hio : (0 : Fin 4) ≠ 3 := by decide
  obtain ⟨N₀, e₀, he⟩ := Δ.exists_isStripTarget
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J 0 1, J 1 2, J 2 3, J 0 3] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  have hP₂ := isNearlySymmetricPathFor_turnedPaths hP₁
  have hA := disc_halfTurn h12.ne A
  have hR₁ := B.1.2.turnClass (M.isCurveFamily_curve 0) (M.isCurveFamily_curve 1)
    (M.isCurveFamily_curve 3) (M.pair 0 1 h01.ne).crosses (M.pair 0 3 hio).crosses
  have κ := h.turnSign_mul_second Δ hins hF hpath x z v A
  have e₁ := turnSign_mul_self (F := F) (sgn := sgn) x.1 y.1 z.1 v.1
  refine ⟨fun h5 => ?_, fun h5 => ?_⟩
  · refine (hasVertexSign_lastEnd Δ (F := F.turned.turned) hemb h23.ne hio.symm h01.ne
      h12.ne' hP₂ hJr.turned.turned (he 0 1 h01.ne) hF.turned.turned h.rectangle h.last
      h.strip hins (G := reversedTori F.abc.bc) hF.1.2.1.symm rfl hA.1 hA.2 (mem_image_of_mem _ hu)
      (fun _ => isRegularDisc_reversed fun _ => isRegularDisc_of_mem Δ hpath h12 A)
      (turnPair_mem (turnPair_mem B.2.2)) (h5.trans_eq (fst_turnPair_twice B.2.2.1).symm)
      (x := z) (y := ⟨v.1, v.2.2, v.2.1⟩) (z := x) (v := ⟨y'.1, y'.2.2, y'.2.1⟩)
      (w := ⟨y.1, y.2.2, y.2.1⟩) (turnClass (turnClass k))).congr hemb ?_
    rw [rectangleValue, topValue, if_pos h5]
    have e₂ := turnSign_mul_self (F := F.turned) (sgn := sgn) y'.1 z.1 v.1 x.1
    have r₂ := h.rigidRectangleSign_twice Δ hins h01.ne h12.ne h23.ne hio hP hJr hF B.1.2 B.2.2 h5
    have hd := h.diskSign_reversed Δ hins hJ hpath h12 hF.turned (z := ⟨v.1, v.2.2, v.2.1⟩)
      (v := ⟨x.1, x.2.2, x.2.1⟩) A
      (sum_endParity_of_rigid Δ h12.ne h23.ne hio.symm h01.ne' hP₁ hJr.turned hF.turned hR₁
        (turnPair_mem B.2.2))
    have alg : ∀ {r r' d d' t t' u u' c : ℤ}, r' = t' * u' * r → d' = u * u' * d → t' * t = c →
        u' * u' = 1 → t * t = 1 → r' * d' = -u * (-t * (c * (d * r))) := by
      rintro r - d - t t' u u' - rfl rfl rfl h₁ h₂
      linear_combination t' * r * u * d * (h₁ - h₂)
    exact alg r₂ hd κ e₂ e₁
  · refine (hasVertexSign_firstEnd Δ (F := F.turned) hemb h12.ne h23.ne hio.symm h01.ne' hP₁
      hJr.turned (he 0 1 h01.ne) hF.turned h.rectangle h.first h.sgn_rotated h.strip hins hF.1.2.1
      rfl (hpath 1 2 h12).path A.1.2 A.2.2 hu (fun _ => isRegularDisc_of_mem Δ hpath h12 A) hR₁
      (turnPair_mem B.2.2) (fifth_lt_dualHeight B.2.2.1 h5)
      (z := ⟨v.1, v.2.2, v.2.1⟩) (v := ⟨x.1, x.2.2, x.2.1⟩) (turnClass k)).congr hemb ?_
    rw [rectangleValue, topValue, if_neg (not_lt.2 h5), ← κ]
    have e₂ := turnSign_mul_self (F := F) (sgn := sgn) x.1 y'.1 z.1 v.1
    have alg : ∀ {r d t t' : ℤ}, t * t = 1 → t' * t' = 1 →
        r * d = -t * (t' * t * (d * (-t' * r))) := by
      intro r d t t' h₁ h₂
      linear_combination -(r * d * t' * t') * h₁ - r * d * h₂
    exact alg e₁ e₂

/-- **The sign beside a disc at the third corner.** -/
theorem hasVertexSign_thirdCorner (x : M.Generator 0 1) (y : M.Generator 1 2)
    {z z' : M.Generator 2 3} (v : M.Generator 0 3) (k : M.RectClass x y z v)
    (A : Degeneration.Disc (M.curve 2) (M.curve 3) (J 2 3) z z') (hu : u ∈ A.2.1)
    (B : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y z' v) :
    (1 / 5 < B.2.1.1 → HasVertexSign (M.curve 2) (M.curve 3) (M.curve 0) (M.curve 1) true
      z'.1 v.1 x.1 y.1 z.1 (turnPair (turnPair B.2.1)) u (turnedFamily (turnedFamily Jr))
      (turnedPaths (turnedPaths ![J 0 1, J 1 2, J 2 3, J 0 3]) 0) hemb
      (rectangleModuli (turnedFamily (turnedFamily Jr)) (turnClass (turnClass k)))
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 2)
      (-turnSign F.turned sgn y.1 z.1 v.1 x.1 * (-turnSign F sgn x.1 y.1 z.1 v.1 *
        (thirdSign F x y * ((pathSystem Δ h.strip hins (by decide) hF.2.1.2.1).diskSign (x := z)
          (y := z') (J 2 3) A.1.1 A.2.1 * rectangleValue F sgn Jr x y z' v B))))) ∧
    (B.2.1.1 ≤ 1 / 5 → HasVertexSign (M.curve 3) (M.curve 0) (M.curve 1) (M.curve 2) false
      v.1 x.1 y.1 z'.1 z.1 (turnPair (turnPair (turnPair B.2.1))) (Duality.halfTurn u)
      (turnedFamily (turnedFamily (turnedFamily Jr)))
      (turnedPaths (turnedPaths (turnedPaths ![J 0 1, J 1 2, J 2 3, J 0 3])) 3) hemb
      (rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnClass (turnClass (turnClass k))))
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 3)
      (-turnSign F.turned.turned sgn z.1 v.1 x.1 y.1 * (-turnSign F.turned sgn y.1 z.1 v.1 x.1 *
        (-turnSign F sgn x.1 y.1 z.1 v.1 * (thirdSign F x y *
          ((pathSystem Δ h.strip hins (by decide) hF.2.1.2.1).diskSign (x := z) (y := z') (J 2 3)
            A.1.1 A.2.1 * rectangleValue F sgn Jr x y z' v B)))))) := by
  have : NeZero M.d := ⟨M.d_pos.ne'⟩
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have hio : (0 : Fin 4) ≠ 3 := by decide
  obtain ⟨N₀, e₀, he⟩ := Δ.exists_isStripTarget
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J 0 1, J 1 2, J 2 3, J 0 3] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  have hP₂ := isNearlySymmetricPathFor_turnedPaths hP₁
  have hA := disc_halfTurn h23.ne A
  have hR₁ := B.1.2.turnClass (M.isCurveFamily_curve 0) (M.isCurveFamily_curve 1)
    (M.isCurveFamily_curve 3) (M.pair 0 1 h01.ne).crosses (M.pair 0 3 hio).crosses
  have hR₂ := hR₁.turnClass (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2)
    (M.isCurveFamily_curve 0) (M.pair 1 2 h12.ne).crosses (M.pair 1 0 h01.ne').crosses
  have κ := h.turnSign_mul_third Δ hins hF hpath x y v A
  have e₀ := turnSign_mul_self (F := F) (sgn := sgn) x.1 y.1 z.1 v.1
  have e₁ := turnSign_mul_self (F := F.turned) (sgn := sgn) y.1 z.1 v.1 x.1
  refine ⟨fun h5 => ?_, fun h5 => ?_⟩
  · refine (hasVertexSign_firstEnd Δ (F := F.turned.turned) hemb h23.ne hio.symm h01.ne h12.ne' hP₂
      hJr.turned.turned (he 0 1 h01.ne) hF.turned.turned h.rectangle h.first h.sgn_rotated h.strip
      hins hF.2.1.2.1 rfl (hpath 2 3 h23).path A.1.2 A.2.2 hu
      (fun _ => isRegularDisc_of_mem Δ hpath h23 A) hR₂ (turnPair_mem (turnPair_mem B.2.2))
      (h5.trans_eq (fst_turnPair_twice B.2.2.1).symm) (y := ⟨v.1, v.2.2, v.2.1⟩) (z := x)
      (v := ⟨y.1, y.2.2, y.2.1⟩) (turnClass (turnClass k))).congr hemb ?_
    rw [rectangleValue, topValue, if_pos h5]
    have r₂ := h.rigidRectangleSign_twice Δ hins h01.ne h12.ne h23.ne hio hP hJr hF B.1.2 B.2.2 h5
    have alg : ∀ {r r' d t t' u u' c : ℤ}, r' = t' * u' * r → t' * t * (u' * u) = c →
        t * t = 1 → u * u = 1 → r' * d = -u * (-t * (c * (d * r))) := by
      rintro r - d t t' u u' - rfl rfl h₁ h₂
      linear_combination -(t' * u' * r * d * u * u) * h₁ - t' * u' * r * d * h₂
    exact alg r₂ κ e₀ e₁
  · refine (hasVertexSign_lastEnd Δ (F := F.turned.turned.turned) hemb hio.symm h01.ne h12.ne
      h23.ne' (isNearlySymmetricPathFor_turnedPaths hP₂) hJr.turned.turned.turned (he 0 1 h01.ne)
      hF.turned.turned.turned h.rectangle h.last h.strip hins (G := reversedTori F.acd.bc)
      hF.2.1.2.1.symm rfl hA.1 hA.2 (mem_image_of_mem _ hu)
      (fun _ => isRegularDisc_reversed fun _ => isRegularDisc_of_mem Δ hpath h23 A)
      (turnPair_mem (turnPair_mem (turnPair_mem B.2.2)))
      ((fifth_lt_dualHeight B.2.2.1 h5).trans_eq (fst_turnPair_twice (turnPair_mem B.2.2).1).symm)
      (x := ⟨v.1, v.2.2, v.2.1⟩) (y := x) (z := y) (v := ⟨z'.1, z'.2.2, z'.2.1⟩)
      (w := ⟨z.1, z.2.2, z.2.1⟩) (turnClass (turnClass (turnClass k)))).congr hemb ?_
    rw [rectangleValue, topValue, if_neg (not_lt.2 h5)]
    have r₃ := h.rigidRectangleSign_twice Δ hins h12.ne h23.ne hio.symm h01.ne' hP₁ hJr.turned
      hF.turned (y := z') (z := ⟨v.1, v.2.2, v.2.1⟩) (v := ⟨x.1, x.2.2, x.2.1⟩) hR₁
      (turnPair_mem B.2.2) (fifth_lt_dualHeight B.2.2.1 h5)
    have hd := h.diskSign_reversed Δ hins hJ hpath h23 hF.turned.turned (y := ⟨v.1, v.2.2, v.2.1⟩)
      (z := x) (v := ⟨y.1, y.2.2, y.2.1⟩) A
      (sum_endParity_of_rigid Δ h23.ne hio.symm h01.ne h12.ne' hP₂ hJr.turned.turned
        hF.turned.turned hR₂ (turnPair_mem (turnPair_mem B.2.2)))
    have e₂ := turnSign_mul_self (F := F.turned.turned) (sgn := sgn) z'.1 v.1 x.1 y.1
    have e₃ := turnSign_mul_self (F := F) (sgn := sgn) x.1 y.1 z'.1 v.1
    have alg : ∀ {r r' d d' t t' u u' w w' c : ℤ}, r' = u' * w' * r → d' = w * w' * d →
        t' * t * (u' * u) = c → t * t = 1 → u * u = 1 → w' * w' = 1 → t' * t' = 1 →
        r' * d' = -w * (-u * (-t * (c * (d * (-t' * r))))) := by
      rintro r - d - t t' u u' w w' - rfl rfl rfl h₁ h₂ h₃ h₄
      linear_combination u' * r * w * d * (h₃ - h₄ - t' * t' * h₁ - t' * t' * t * t * h₂)
    exact alg r₃ hd κ e₀ e₁ e₂ e₃

/-- **The sign beside a disc at the last corner.** -/
theorem hasVertexSign_lastCorner (x : M.Generator 0 1) (y : M.Generator 1 2)
    (z : M.Generator 2 3) {v' v : M.Generator 0 3} (k : M.RectClass x y z v)
    (A : Degeneration.Disc (M.curve 0) (M.curve 3) (J 0 3) v' v) (hu : u ∈ A.2.1)
    (B : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y z v') :
    (1 / 5 < B.2.1.1 → HasVertexSign (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) false
      x.1 y.1 z.1 v'.1 v.1 B.2.1 u Jr (J 0 3) hemb (rectangleModuli Jr k)
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 0)
      (rectangleValue F sgn Jr x y z v' B * (pathSystem Δ h.strip hins (by decide)
        hF.2.1.2.2).diskSign (x := v') (y := v) (J 0 3) A.1.1 A.2.1)) ∧
    (B.2.1.1 ≤ 1 / 5 → HasVertexSign (M.curve 3) (M.curve 0) (M.curve 1) (M.curve 2) true
      v'.1 x.1 y.1 z.1 v.1 (turnPair (turnPair (turnPair B.2.1))) (Duality.halfTurn u)
      (turnedFamily (turnedFamily (turnedFamily Jr)))
      (turnedPaths (turnedPaths (turnedPaths ![J 0 1, J 1 2, J 2 3, J 0 3])) 0) hemb
      (rectangleModuli (turnedFamily (turnedFamily (turnedFamily Jr)))
        (turnClass (turnClass (turnClass k))))
      (frameOrientation Jr F sgn x.1 y.1 z.1 v.1 3)
      (-turnSign F.turned.turned sgn z.1 v.1 x.1 y.1 * (-turnSign F.turned sgn y.1 z.1 v.1 x.1 *
        (-turnSign F sgn x.1 y.1 z.1 v.1 * (rectangleValue F sgn Jr x y z v' B *
          (pathSystem Δ h.strip hins (by decide) hF.2.1.2.2).diskSign (x := v') (y := v) (J 0 3)
            A.1.1 A.2.1))))) := by
  have : NeZero M.d := ⟨M.d_pos.ne'⟩
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have hio : (0 : Fin 4) ≠ 3 := by decide
  obtain ⟨N₀, e₀, he⟩ := Δ.exists_isStripTarget
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J 0 1, J 1 2, J 2 3, J 0 3] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  have hP₃ := isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP₁)
  have hA := disc_halfTurn hio A
  refine ⟨fun h5 => ?_, fun h5 => ?_⟩
  · refine (hasVertexSign_lastEnd Δ hemb h01.ne h12.ne h23.ne hio hP hJr (he 0 1 h01.ne) hF
      h.rectangle h.last h.strip hins hF.2.1.2.2 rfl A.1.2 A.2.2 hu
      (fun _ => isRegularDisc_of_mem Δ hpath h03 A) B.2.2 h5 k).congr hemb ?_
    rw [rectangleValue, topValue, if_pos h5]
    rfl
  · have hR₁ := B.1.2.turnClass (M.isCurveFamily_curve 0) (M.isCurveFamily_curve 1)
      (M.isCurveFamily_curve 3) (M.pair 0 1 h01.ne).crosses (M.pair 0 3 hio).crosses
    have hR₃ := (hR₁.turnClass (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2)
      (M.isCurveFamily_curve 0) (M.pair 1 2 h12.ne).crosses (M.pair 1 0 h01.ne').crosses).turnClass
      (M.isCurveFamily_curve 2) (M.isCurveFamily_curve 3) (M.isCurveFamily_curve 1)
      (M.pair 2 3 h23.ne).crosses (M.pair 2 1 h12.ne').crosses
    have hF₃ := hF.turned.turned.turned
    refine (hasVertexSign_firstEnd Δ (F := F.turned.turned.turned) hemb hio.symm h01.ne
      h12.ne h23.ne' hP₃ hJr.turned.turned.turned (he 0 1 h01.ne) hF₃ h.rectangle h.first
      h.sgn_rotated h.strip hins (G := F.turned.turned.turned.abc.ab) hF₃.1.1 rfl (hP₃ 0) hA.1 hA.2
      (mem_image_of_mem _ hu)
      (fun _ => isRegularDisc_reversed fun _ => isRegularDisc_of_mem Δ hpath h03 A)
      hR₃ (turnPair_mem (turnPair_mem (turnPair_mem B.2.2)))
      ((fifth_lt_dualHeight B.2.2.1 h5).trans_eq (fst_turnPair_twice (turnPair_mem B.2.2).1).symm)
      (w := ⟨v.1, v.2.2, v.2.1⟩) (x := ⟨v'.1, v'.2.2, v'.2.1⟩) (y := x) (z := y)
      (v := ⟨z.1, z.2.2, z.2.1⟩) (turnClass (turnClass (turnClass k)))).congr hemb ?_
    rw [rectangleValue, topValue, if_neg (not_lt.2 h5)]
    have r₃ := h.rigidRectangleSign_twice Δ hins h12.ne h23.ne hio.symm h01.ne' hP₁ hJr.turned
      hF.turned (y := z) (z := ⟨v'.1, v'.2.2, v'.2.1⟩) (v := ⟨x.1, x.2.2, x.2.1⟩) hR₁
      (turnPair_mem B.2.2) (fifth_lt_dualHeight B.2.2.1 h5)
    have hd := h.diskSign_halfTurn_last hins hF x.2 y.2 z.2
      (sum_endParity_of_rigid Δ h01.ne h12.ne h23.ne hio hP hJr hF B.1.2 B.2.2)
      (endParity_add_of_disc Δ hpath h.strip hins h03 hF.2.1.2.2 A)
      (P := {J : M.PathOn | (Δ.pairData 0 3 hio).IsPath J})
      (P' := {J : M.PathOn | (Δ.pairData 3 0 hio.symm).IsPath J})
      (fun _ hJ => isTamedPath_of_isPath hJ) (fun _ hJ => isTamedPath_of_isPath hJ)
      (fun J hJ => isNearlySymmetricPathFor_turnedPaths (P := fun _ => J) (fun _ => hJ) 3)
      (hpath 0 3 h03).path
      (isNearlySymmetricPathFor_turnedPaths (P := fun _ => J 0 3) (fun _ => hJ 0 3) 3) A.1.1 A.2.1
    have k₁ := h.turnSign_round (F := F) x.2 y.2 z.2 v.2
    have k₂ := h.turnSign_round (F := F) x.2 y.2 z.2 v'.2
    have e₁ := turnSign_mul_self (F := F.turned.turned.turned) (sgn := sgn) v.1 x.1 y.1 z.1
    have e₂ := turnSign_mul_self (F := F.turned.turned.turned) (sgn := sgn) v'.1 x.1 y.1 z.1
    have e₃ := turnSign_mul_self (F := F) (sgn := sgn) x.1 y.1 z.1 v'.1
    have alg : ∀ {r r' d d' t t' u u' w w' p p' : ℤ}, r' = u' * w' * r → d' = p * p' * d →
        t * u * (w * p) = 1 → t' * u' * (w' * p') = 1 → p * p = 1 → p' * p' = 1 → t' * t' = 1 →
        r' * d' = -w * (-u * (-t * (-t' * r * d))) := by
      rintro r - d - t t' u u' w w' p p' rfl rfl h₁ h₂ h₃ h₄ h₅
      have a₁ : t * u * w = p := by linear_combination p * h₁ - t * u * w * h₃
      have a₂ : u' * w' * p' = t' := by linear_combination t' * h₂ - u' * w' * p' * h₅
      linear_combination r * d * p * a₂ - r * d * t' * a₁
    exact alg r₃ hd k₁ k₂ e₁ e₂ e₃

end Vertices

variable {L₁ L₂ L₃ L₄ : M.FamilyOn} (hL₁ : Δ.IsRegularFamily 4 J 0 1 2 L₁)
  (hL₂ : Δ.IsRegularFamily 4 J 0 2 3 L₂) (hL₃ : Δ.IsRegularFamily 4 J 1 2 3 L₃)
  (hL₄ : Δ.IsRegularFamily 4 J 0 1 3 L₄)
  (o012 : TriangleOrientation (pathSystem Δ h.strip hins (by decide) hF.1.1)
    (pathSystem Δ h.strip hins (by decide) hF.1.2.1)
    (pathSystem Δ h.strip hins (by decide) hF.1.2.2)
    (J 0 1) (J 1 2) (J 0 2) (tamedFamilies M 0 1 2) ∅)
  (o023 : TriangleOrientation (pathSystem Δ h.strip hins (by decide) hF.1.2.2)
    (pathSystem Δ h.strip hins (by decide) hF.2.1.2.1)
    (pathSystem Δ h.strip hins (by decide) hF.2.1.2.2)
    (J 0 2) (J 2 3) (J 0 3) (tamedFamilies M 0 2 3) ∅)
  (o123 : TriangleOrientation (pathSystem Δ h.strip hins (by decide) hF.1.2.1)
    (pathSystem Δ h.strip hins (by decide) hF.2.1.2.1)
    (pathSystem Δ h.strip hins (by decide) hF.2.2)
    (J 1 2) (J 2 3) (J 1 3) (tamedFamilies M 1 2 3) ∅)
  (o013 : TriangleOrientation (pathSystem Δ h.strip hins (by decide) hF.1.1)
    (pathSystem Δ h.strip hins (by decide) hF.2.2)
    (pathSystem Δ h.strip hins (by decide) hF.2.1.2.2)
    (J 0 1) (J 1 3) (J 0 3) (tamedFamilies M 0 1 3) ∅)
  (h012 : ∀ x y v ψ K r b, o012.sign (x := x) (y := y) (v := v) ψ K r b =
    triangleOrientationSign t F.abc x.1 y.1 v.1 K r b)
  (h023 : ∀ x y v ψ K r b, o023.sign (x := x) (y := y) (v := v) ψ K r b =
    triangleOrientationSign t F.acd x.1 y.1 v.1 K r b)
  (h123 : ∀ x y v ψ K r b, o123.sign (x := x) (y := y) (v := v) ψ K r b =
    triangleOrientationSign t F.bcd x.1 y.1 v.1 K r b)
  (h013 : ∀ x y v ψ K r b, o013.sign (x := x) (y := y) (v := v) ψ K r b =
    triangleOrientationSign t F.abd x.1 y.1 v.1 K r b)
  {μ : ℤ} (hμ : IsLowerNeckSign t sgn μ)
  {S : ∀ {x : M.Generator 0 1} {y : M.Generator 1 2} {z : M.Generator 2 3} {v : M.Generator 0 3},
    M.RectClass x y z v → Prop} (hkept : IsKeptByPieces J S) {σ : ℝ → ℝ} {T a b : ℝ}
  (hPl : IsPlumbing Δ 4 0 1 2 3 J L₁ L₂ L₃ L₄ S σ T a b Jr)
include hJ hpath hL₁ hL₂ hL₃ hL₄ h012 h023 h123 h013 hμ hkept hPl

/-- **The signs of the ends of a class** of index zero in the frames that read them. -/
theorem hasEndSigns (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin M.d → ℂ)
      (torus (range ∘ M.curve b)) (torus (range ∘ M.curve a)) e)
    {x : M.Generator 0 1} {y : M.Generator 1 2} {z : M.Generator 2 3} {v : M.Generator 0 3}
    {k : M.RectClass x y z v}
    (hk0 : Polygon.IsRectangleClassIndex (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) k 0)
    (hkS : S k)
    (hends : M.HasEndsOver hemb (M.indexSelection 0 1 2 3) J Jr L₁ L₂ L₃ L₄ k) :
    HasEndSigns J L₁ L₂ L₃ L₄ Jr hemb k (configurationSign
      (fun x y t => (pathSystem Δ h.strip hins (by decide) hF.1.1).diskSign (x := x) (y := y)
        (J 0 1) t.1.1 t.2.1)
      (fun x y t => (pathSystem Δ h.strip hins (by decide) hF.1.2.1).diskSign (x := x) (y := y)
        (J 1 2) t.1.1 t.2.1)
      (fun x y t => (pathSystem Δ h.strip hins (by decide) hF.2.1.2.1).diskSign (x := x) (y := y)
        (J 2 3) t.1.1 t.2.1)
      (fun x y t => (pathSystem Δ h.strip hins (by decide) hF.2.1.2.2).diskSign (x := x) (y := y)
        (J 0 3) t.1.1 t.2.1)
      (fun x y v t => o012.triangleSign (x := x) (y := y) (v := v) L₁ t.1.1 t.2.1)
      (fun x y v t => o023.triangleSign (x := x) (y := y) (v := v) L₂ t.1.1 t.2.1)
      (fun x y v t => o123.triangleSign (x := x) (y := y) (v := v) L₃ t.1.1 t.2.1)
      (fun x y v t => o013.triangleSign (x := x) (y := y) (v := v) L₄ t.1.1 t.2.1)
      (rectangleValue F sgn Jr) (secondSign F) (thirdSign F)
      (fun _ => neckSign F μ z) x y z v) := by
  have : NeZero M.d := ⟨M.d_pos.ne'⟩
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have hio : (0 : Fin 4) ≠ 3 := by decide
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J 0 1, J 1 2, J 2 3, J 0 3] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hP₁ := isNearlySymmetricPathFor_turnedPaths hP
  have hm := hPl.family.moved
  have u₀ := turnSign_eq_one_or (F := F) (sgn := sgn) x.1 y.1 z.1 v.1
  have u₁ := turnSign_eq_one_or (F := F.turned) (sgn := sgn) y.1 z.1 v.1 x.1
  have u₂ := turnSign_eq_one_or (F := F.turned.turned) (sgn := sgn) z.1 v.1 x.1 y.1
  have e₀ := turnSign_mul_self (F := F) (sgn := sgn) x.1 y.1 z.1 v.1
  have e₁ := turnSign_mul_self (F := F.turned) (sgn := sgn) y.1 z.1 v.1 x.1
  -- the orientations of the class in the four frames
  obtain ⟨C, C₁, C₂, C₃, hO⟩ := exists_isOrientedClass_frameOrientation_of_ends hJ h01 h12 h23 hPl
    he hF h.rectangle hk0 hkS hends u₀
    (Int.isUnit_iff.1 ((Int.isUnit_iff.2 u₀).mul (Int.isUnit_iff.2 u₁)))
    (Int.isUnit_iff.1 ((Int.isUnit_iff.2 u₁).mul (Int.isUnit_iff.2 u₂)))
    (isTurnSign_frameOrientation Δ h01.ne h12.ne h23.ne hio hP hm
      (he 0 1 h01.ne) hF h.rectangle k hk0 (h.isTurnModelSign x.2 y.2 z.2 v.2 hins _))
    (isDoubleTurnSign_frameOrientation₀₂ Δ h01.ne h12.ne h23.ne hio hP hm
      (he 0 1 h01.ne) hF h.rectangle k hk0 (h.isDoubleTurnModelSign x.2 y.2 z.2 v.2 hins _))
    (isDoubleTurnSign_frameOrientation₁₃ Δ h01.ne h12.ne h23.ne hio hP hm
      (he 0 1 h01.ne) hF h.rectangle k hk0 (h.isDoubleTurnModelSign (F := F.turned) y.2 z.2
        ⟨v.2.2, v.2.1⟩ ⟨x.2.2, x.2.1⟩ hins _))
  rw [show -turnSign F sgn x.1 y.1 z.1 v.1 * (turnSign F sgn x.1 y.1 z.1 v.1 *
      turnSign F.turned sgn y.1 z.1 v.1 x.1) = -turnSign F.turned sgn y.1 z.1 v.1 x.1 by
        linear_combination -turnSign F.turned sgn y.1 z.1 v.1 x.1 * e₀,
    show -turnSign F.turned sgn y.1 z.1 v.1 x.1 * (turnSign F.turned sgn y.1 z.1 v.1 x.1 *
      turnSign F.turned.turned sgn z.1 v.1 x.1 y.1) =
        -turnSign F.turned.turned sgn z.1 v.1 x.1 y.1 by
        linear_combination -turnSign F.turned.turned sgn z.1 v.1 x.1 y.1 * e₁] at hO
  have hS : IsRectangleSpace (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x.1 y.1 z.1 v.1
      (rectangleModuli Jr k) :=
    have hcoef := Δ.hasRectangleCoefficients h01.ne h12.ne h23.ne
      (![J 0 1, J 1 2, J 2 3, J 0 3]) _
    isRectangleSpace_of_moved hcoef hm (fun _ hq => isSmoothRectangle_of_mem hq)
      (Δ.hasNearbyRectangleSections_const h01.ne h12.ne h23.ne hio hP (he 0 1 h01.ne)
        (by norm_num) (by norm_num) hm hcoef _)
  refine ⟨C, C₁, C₂, C₃, _, _, _, _, _, _, _, hO, fun t ht => ?_, ?_, ?_,
    fun t u hu => h.hasVertexSign_firstCorner Δ hins hF hJ hpath hemb hm y z v k t.1.2.1 hu t.1.2.2,
    fun t u hu => h.hasVertexSign_secondCorner Δ hins hF hJ hpath hemb hm x z v k t.1.2.1 hu
      t.1.2.2,
    fun t u hu => h.hasVertexSign_thirdCorner Δ hins hF hJ hpath hemb hm x y v k t.1.2.1 hu
      t.1.2.2,
    fun t u hu => h.hasVertexSign_lastCorner Δ hins hF hJ hpath hemb hm x y z k t.1.2.2 hu
      t.1.2.1⟩
  · have hκ : ∀ n : ℕ, IsUnit ((-1 : ℤ) ^ n) := fun n => isUnit_one.neg.pow n
    have hunit := fun {a b : Fin 4} (hab : a < b) os {x x' : M.Generator a b} A =>
      isUnit_diskSign_of_isRegularPath Δ hab.ne (hpath a b hab) (by norm_num) (by norm_num) os
        (x := x) (y := x') A
    refine Int.isUnit_iff.1 ?_
    rcases t with ((((⟨p, A, B⟩ | ⟨q, A, B⟩) | ⟨x', A, B⟩) | ⟨y', A, B⟩) | ⟨z', A, B⟩) |
        ⟨v', B, A⟩ <;>
      simp only [configurationSign] <;> simp only [Weighted.rectangleGlue] at ht <;>
      subst ht
    · exact (isUnit_triangleSign hpath h01 h12 hL₁ o012 (mem_tamedFamilies Δ hL₁) A).mul
        (isUnit_triangleSign hpath (h01.trans h12) h23 hL₂ o023 (mem_tamedFamilies Δ hL₂) B)
    · exact ((Int.isUnit_iff.2 hμ.1).mul (hκ _)).mul
        ((isUnit_triangleSign hpath h12 h23 hL₃ o123 (mem_tamedFamilies Δ hL₃) A).mul
        (isUnit_triangleSign hpath h01 (h12.trans h23) hL₄ o013 (mem_tamedFamilies Δ hL₄) B))
    · obtain ⟨u, hu, -⟩ := A.2.2
      exact (hunit h01 _ A).mul (h.isUnit_rectangleValue Δ hF hJ hm B
        (hPl.frames _ _ _ _ _ (hkept.first u hu hkS) B.1.2 _ B.2.2))
    · obtain ⟨u, hu, -⟩ := A.2.2
      exact (hκ _).mul ((hunit h12 _ A).mul (h.isUnit_rectangleValue Δ hF hJ hm B
        (hPl.frames _ _ _ _ _ (hkept.second u hu hkS) B.1.2 _ B.2.2)))
    · obtain ⟨u, hu, -⟩ := A.2.2
      exact (hκ _).mul ((hunit h23 _ A).mul (h.isUnit_rectangleValue Δ hF hJ hm B
        (hPl.frames _ _ _ _ _ (hkept.third u hu hkS) B.1.2 _ B.2.2)))
    · obtain ⟨u, hu, -⟩ := A.2.2
      exact (h.isUnit_rectangleValue Δ hF hJ hm B
        (hPl.frames _ _ _ _ _ (hkept.last u hu hkS) B.1.2 _ B.2.2)).mul
        (hunit (h01.trans (h12.trans h23)) _ A)
  · intro w Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q hQ hplumb
    exact hasNeckSign_upper hJ h01 h12 h23 hPl he hS hF o012 o023 h.triangle h.rectangle h.neck
      (mem_tamedFamilies Δ hL₁) (mem_tamedFamilies Δ hL₂) (fun r f => h012 _ _ _ _ _ r f)
      (fun r f => h023 _ _ _ _ _ r f) w.1.2.1.2.2 w.1.2.2.2.2 hQ hplumb
  · intro w Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R₀ B Q hQ hR₀ hco
    have hnear := Δ.hasNearbyRectangleSections_const h12.ne h23.ne hio.symm h01.ne' hP₁
      (he 0 1 h01.ne) (p := 4) (by norm_num) (by norm_num) hm.turned
      (Δ.hasRectangleCoefficients h12.ne h23.ne hio.symm _ _)
      (rectangleModuli (turnedFamily Jr) (turnClass k))
    have key := hasNeckSign_lower hJ h01 h12 h23 hPl he (isRectangleSpace_of_moved
        (Δ.hasRectangleCoefficients h12.ne h23.ne hio.symm _ _) hm.turned
        (fun _ hq => isSmoothRectangle_of_mem hq) hnear)
      hF o123 h.strip hins h.triangle h.rectangle h.neck (mem_tamedFamilies Δ hL₃)
      (fun r f => h123 _ _ _ _ _ r f) w.1.2.1.2.2 w.1.2.2.2.2 hQ hR₀ hco
    obtain ⟨hSc, hr, hA, hmap, hlin, hb⟩ := turnedPiece_facts hJ h01 h12 h23 hPl he hF
      w.1.2.2.2.2 hQ.joined.snd (hQ.nondegenerate true) (hQ.radius_eq true) hQ.lead_snd hQ.zero_snd
      hQ.sol_snd
    rw [h.lowerNeckValue_eq hins hμ hF (mem_tamedFamilies Δ hL₃) (mem_tamedFamilies Δ hL₄)
      (fun z hz => (hPl.fourth.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) o123 o013
      (mem_tamedFamilies Δ hL₄) _ (fun r f => h013 _ _ _ _ _ r f) _ w.1.2.2.2.2 hSc hr hA hmap hlin
      hb] at key
    exact key

end IsNormalisedSystem

end RefinedNotions.SignedNaturality

end
