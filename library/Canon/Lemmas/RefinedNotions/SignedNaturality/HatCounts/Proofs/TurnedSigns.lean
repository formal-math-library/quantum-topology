/-
The signs of the discs of two families of circles in the other order.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Proofs.TurnedCoordinates
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CoordinateSystem
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.MultiDiagrams
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.TurnedDiscs

/-!
# The signs of turned discs

A system of orientations for two families of circles in the other order gives one for the families
in their order.  The signs of a rigid disc and of the disc turned round are the same for the two
systems, up to one sign for each two generators.  So signed numbers of discs agree up to this sign.
The absolute signs of a disc and of the disc turned round differ by signs at the generators.

## Main results

* `RefinedNotions.SignedNaturality.levelCount_reverse`: signed numbers with weights.
* `RefinedNotions.SignedNaturality.exists_disc_turnDisc`: the absolute signs.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FarFloer.Signs
open FloerTheory (isTamedPath_revPath)
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Gen Cls Disc)
open FloerAnalysis.Orientation (FramedTori IsTamedPath)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
  {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {x x' : Gen a b}

/-- Sums over the discs turned round. -/
theorem levelCount_turnDisc
    (s : Disc b a (fun s => P (1 - s)) ⟨x'.1, x'.2.symm⟩ ⟨x.1, x.2.symm⟩ → ℤ)
    (Q : Disc b a (fun s => P (1 - s)) ⟨x'.1, x'.2.symm⟩ ⟨x.1, x.2.symm⟩ → ℤ → Prop) (n : ℤ) :
    levelCount s Q n = levelCount (fun t => s (turnDisc ha hb hab t))
      (fun t => Q (turnDisc ha hb hab t)) n :=
  (finsum_eq_of_bijective _ ((Equiv.ofBijective _ (bijective_turnDisc ha hb hab)).subtypeEquiv
    fun _ => Iff.rfl).bijective fun _ => rfl).symm

variable (o : CoherentOrientation
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        IsTamedPath (torus (range ∘ b)) (torus (range ∘ a)) J}
      (torus (range ∘ b)) (torus (range ∘ a)))
  {F : FramedTori (d := d) (torus (range ∘ b)) (torus (range ∘ a))} (hF : F.ExtendsLocally)
  (hP : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) P)
include ha hb hab hP

/-- **The signs of the discs turned round** are those of the turned system, up to one sign. -/
theorem diskSign_turnDisc (t : Disc a b P x x') :
    o.diskSign (x := ⟨x'.1, x'.2.symm⟩) (y := ⟨x.1, x.2.symm⟩) (fun s => P (1 - s))
        (turnDisc ha hb hab t).1.1 (turnDisc ha hb hab t).2.1 =
      -turnSign (levelSum F x'.1) (levelSum F x.1) *
        (turnedOrientation o hF (fun _ h => h) fun _ h => isTamedPath_revPath h).diskSign (x := x)
          (y := x') P t.1.1 t.2.1 := by
  set o' := turnedOrientation o hF (fun _ h => h) fun _ h => isTamedPath_revPath h
  have h := diskSign_turnedOrientation o hF (fun _ h => h) (fun _ h => isTamedPath_revPath h)
    (x := ⟨x'.1, x'.2.symm⟩) (y := ⟨x.1, x.2.symm⟩) (J := revPath P) (isTamedPath_revPath hP)
    ((revPath_revPath P).symm ▸ hP) (turnDisc ha hb hab t).1.1 (turnDisc ha hb hab t).2.1
  have h1 := (congr (congrArg₂ (fun R φ => o'.diskSign (x := x) (y := x') R φ) (revPath_revPath P)
    (classEquiv_classEquiv t.1.1)) (((image_image _ _ _).trans (image_congr fun u _ =>
      Duality.halfTurn_halfTurn u)).trans (image_id t.2.1))).symm.trans h
  rw [h1, ← mul_assoc, neg_mul_neg]
  rcases turnSign_eq_one_or (levelSum F x'.1) (levelSum F x.1) with e | e <;> rw [e] <;> simp <;>
    rfl

/-- **Signed counts of the discs turned round** are counts with the turned system. -/
theorem levelCount_reverse (w : Cls b a ⟨x'.1, x'.2.symm⟩ ⟨x.1, x.2.symm⟩ → ℤ)
    (Q : Cls b a ⟨x'.1, x'.2.symm⟩ ⟨x.1, x.2.symm⟩ → ℤ → Prop) (n : ℤ) :
    levelCount (fun t : Disc b a (fun s => P (1 - s)) ⟨x'.1, x'.2.symm⟩ ⟨x.1, x.2.symm⟩ =>
        w t.1.1 * o.diskSign (x := ⟨x'.1, x'.2.symm⟩) (y := ⟨x.1, x.2.symm⟩) (fun s => P (1 - s))
          t.1.1 t.2.1) (fun t => Q t.1.1) n =
      levelCount (fun t : Disc a b P x x' => w (Duality.classEquiv t.1.1) *
          -turnSign (levelSum F x'.1) (levelSum F x.1) *
            (turnedOrientation o hF (fun _ h => h) fun _ h => isTamedPath_revPath h).diskSign
              (x := x) (y := x') P t.1.1 t.2.1) (fun t => Q (Duality.classEquiv t.1.1)) n := by
  rw [levelCount_turnDisc ha hb hab]
  exact finsum_congr fun t => (congrArg (w _ * ·) (diskSign_turnDisc ha hb hab o hF hP t.1)).trans
    (mul_assoc _ _ _).symm

omit ha hb hab hP in
/-- **The absolute signs of the discs turned round** are those of the discs, up to signs at the
generators. -/
theorem exists_disc_turnDisc {n : ℕ} (D : MultiDiagram n) {i j : Fin n} (hij : i ≠ j) :
    ∃ μ ν : D.Generator i j → ℤˣ, ∀ {P : D.PathOn},
      IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) P →
      ∀ {x y : D.Generator i j} (t : Disc (D.curve i) (D.curve j) P x y),
        (absoluteRule _ _).disc (turnDisc (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
          (D.transverse i j hij) t) = (μ x * ν y : ℤˣ) * (absoluteRule _ _).disc t := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hi := (areCrossing_curve D).isSmoothFamily i
  have hj := (areCrossing_curve D).isSmoothFamily j
  have hc := D.transverse i j hij
  have hc' := D.transverse j i hij.symm
  have hF := extendsLocally_discFrames hj hi hc'
  obtain ⟨μ, hμ⟩ := exists_hasSignRatio_turnedOrientation hi.1 hj.1 hc hi.2 hj.2
    (isSignSystem_stripSigns D.d) (isNormalised_stripSigns D.d)
    (isCoordinateSystem_discOrientation hi hj hc) hF
    ((nonempty_lowerFrame hj hi hc').some.isCoordinateFrame hj.1 hj.2)
    ((nonempty_upperFrame hj hi hc').some.isCoordinateFrame hi.1 hi.2)
  refine ⟨fun x => (levelSum (discFrames hj hi hc') x.1).negOnePow * μ x, μ,
    fun {P} hP x y t => ?_⟩
  have e1 : (absoluteRule D.Surface D.d).disc t =
      (discOrientation hi hj hc).diskSign (x := x) (y := y) P t.1.1 t.2.1 := dif_pos ⟨hi, hj, hc⟩
  have e2 : (absoluteRule D.Surface D.d).disc (turnDisc hi.1 hj.1 hc t) =
      (discOrientation hj hi hc').diskSign (x := ⟨y.1, y.2.symm⟩) (y := ⟨x.1, x.2.symm⟩)
        (revPath P) (Duality.classEquiv t.1.1) (Duality.halfTurn '' t.2.1) := dif_pos ⟨hj, hi, hc'⟩
  rw [e1]
  refine e2.trans ((diskSign_halfTurn_eq_turnedOrientation hF (discOrientation hj hi hc') hP t.1.1
    t.2.1).trans ((congrArg _ (diskSign_eq_mul_of_hasSignRatio (hμ x y t.1.1) P t.2.1)).trans ?_))
  push_cast
  ring

end RefinedNotions.SignedNaturality
