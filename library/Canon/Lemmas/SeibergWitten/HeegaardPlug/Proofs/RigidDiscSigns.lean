/-
Signs of the rigid discs of a generic Heegaard diagram as signs of operators on the strip.
-/
import Canon.Lemmas.FloerApplications.Signs.DiagramCoordinates
import Canon.Lemmas.FloerApplications.Signs.Dual.Proofs.TurnedCoordinates
import Canon.Lemmas.FloerAnalysis.GenericCurves.DiscRep
import Canon.Lemmas.FloerAnalysis.SquareStrip.DiscSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RigidDiscs

/-!
# Signs of the rigid discs of a generic diagram

Frames of the two tori of a diagram give signs to operators between square integrable paths on the
strip.  Here the tori are in the other order, so a rigid disc is turned by a half turn.  The
linearised equation along it, with a clock, has the sign of the disc, up to signs at the generators.

## Main result

* `SeibergWitten.HeegaardPlug.IsGenericDiagram.exists_isGreenLine`: **coherent signs.**
-/

open FarFloer.Signs FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open HeegaardFloer Metric FurtherProofs.InstantonKnot Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}

/-- **Coherent signs of the rigid discs** of a generic diagram in given frames of the two tori.
Turns keep the signs of the operators, and `υ` changes along each rigid disc. -/
theorem IsGenericDiagram.exists_isGreenLine (hE : IsGenericDiagram E) {or : E.Orientations}
    (hor : IsCoordinateOrientation or)
    {F : FramedTori (d := E.genus + 1 - 1) (torus (range ∘ E.upper)) (torus (range ∘ E.lower))}
    (hF : F.ExtendsLocally) (hFα : IsCoordinateFrame (torus (range ∘ E.upper)) F.frameα)
    (hFβ : IsCoordinateFrame (torus (range ∘ E.lower)) F.frameβ)
    {β : {a : Fin (E.genus + 1 - 1) → ℝ // IsGeneric a} →
      IntervalFunctions (E.genus + 1 - 1) 0 1 →L[ℝ] IntervalFunctions (E.genus + 1 - 1) 0 1}
    (hβ : ∀ a, IsSliceTerm (fun _ => diagI a.1) (β a)) :
    ∃ τ, IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) β τ ∧
      (∀ {k : ℤ} {a b a' b' : {a : Fin (E.genus + 1 - 1) → ℝ // IsGeneric a}},
        a.1 = shiftEnd k a'.1 → b.1 = shiftEnd k b'.1 →
          FramesTurnSigns (TR.endRotation (shiftEnd k 0)) β τ a b a' b') ∧
      ∃ μ υ : E.Generator → ℤˣ, ∀ {s : Manifold.VectorFieldClass (𝓡 3) Y}
        {x y : E.spinGenerators s} {n : ℤ} (q : RigidDisc y x n),
        υ x.1 = -υ y.1 ∧ Odd (levelSum F x.1.1 + levelSum F y.1.1) ∧
        ∀ {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}, Duality.halfTurn u ∈ q.1.2.1 →
        ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : E.Surface} {m : ℕ}
          (D : RegularDisc p E.upper E.lower z x.1.1 y.1.1 u m) {k : ℤ}
          {G : ℝ × ℝ → (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ)},
          let r := Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)
          IsGauge F r x.1.1 y.1.1 k G →
            2 * k = 1 + levelSum F x.1.1 - levelSum F y.1.1 ∧
            HasClockSign r G (τ ⟨F.angle x.1.1, F.isGeneric x.1.1 ⟨x.1.2.2, x.1.2.1⟩⟩
              ⟨shiftEnd k (F.angle y.1.1),
                isGeneric_shiftEnd k (F.isGeneric y.1.1 ⟨y.1.2.2, y.1.2.1⟩)⟩)
              (μ y.1 * μ x.1 * υ y.1 * q.sign or) := by
  have hd : 0 < E.genus + 1 - 1 := hE.genus_pos
  obtain ⟨os, hos, rfl⟩ := hor
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion (E.genus + 1 - 1)
  obtain ⟨μ, υ, hμ⟩ := IsCoordinateSystem.exists_diskSign_halfTurn
    (P := AnalyticBridge.pointed E hd) hos hsys hins hF hFα hFβ
  obtain ⟨τ, hτ, hturn, hsign⟩ := exists_isGreenLine_discs hsys hins hF (fun _ h => h) hβ
  refine ⟨τ, hτ, hturn, μ, υ, fun {s x y n} q => ?_⟩
  have hJ := E.isTamedPath hE.mem_genericPaths.1
  let or := restrictPaths os fun _ h => E.isTamedPath h
  have h1 : os.diskSign (x := y.1) (y := x.1) (complexStructurePath E.SymProduct) q.1.1.1 q.1.2.1 =
      q.sign or :=
    diskSign_eq_of_sign_eq (o := or) (o' := os) hE.mem_genericPaths.1 hJ (fun _ _ _ _ => rfl) _
  obtain ⟨h2, h3⟩ := hμ hJ (h1.trans_ne (hE.isUnit_sign or q).ne_zero)
  have h4 := h3.trans (congrArg _ h1)
  have h5 := h4.trans_ne (mul_ne_zero (by simp) (hE.isUnit_sign or q).ne_zero)
  refine ⟨h2, ?_, fun {u} hu p _ z m D k G => ?_⟩
  · have h6 := even_one_add_levels_of_diskSign_ne_zero _ hF (fun _ h => h) h5
    obtain ⟨c, hc⟩ : Even (1 + levelSum F x.1.1 + levelSum F y.1.1) := h6
    exact ⟨c - 1, by omega⟩
  intro r hG
  obtain ⟨ε, hε⟩ : ∃ ε, (orientationOfSigns hsys hins hF fun _ h => h).HasDiskSign
      (x := swapPoint _ _ x.1) (y := swapPoint _ _ y.1)
      (revPath (complexStructurePath E.SymProduct)) (Duality.classEquiv q.1.1.1)
      (Duality.halfTurn '' q.1.2.1) ε := by
    by_contra! hne
    exact h5 ((if_neg (hne 1)).trans (if_neg (hne (-1))))
  obtain rfl := (diskSign_eq _ hε).symm.trans h4
  obtain ⟨-, hw, hφ, -⟩ := (GLUB.eq_setOf_isTranslate q.1.2.2 hu).2
  have h6 : Duality.classEquiv q.1.1.1 = Quot.mk _ ⟨u, D.isWhitneyDisk⟩ := by
    rw [← hφ]
    exact congrArg (Quot.mk _) (Subtype.ext (Duality.halfTurn_halfTurn u))
  exact hsign hε u ⟨_, hu, Duality.halfTurn_halfTurn u⟩ (r := r)
    (isSmoothlyOver_of_isOver (h6 ▸ D.isOver_chartRep))
    (fun a ha => (D.isSectionOf.2 a ha).symm.trans (Transverse.diskExtension_stripPoint u a).symm)
    D.isLinearization_chartRep hG

end SeibergWitten.HeegaardPlug
