/-
Signs of the rigid discs of a diagram in frames that are standard near the edges.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.FramedDiscs
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SummandChanges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PotentialTerms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RigidDiscSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WidePotential
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Rigid discs in frames that are standard near the edges

The signs of the rigid discs of a diagram are those of operators between square integrable paths, in
the official frames along the discs. We read them in the frames of the wide strip, whose vectors
move one point each near the edges.

## Main result

* `SeibergWitten.HeegaardPlug.IsGenericDiagram.nonempty_stripSigns`: **coherent signs on the strip**
  in these frames.
-/

open FarFloer.Signs Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold Metric Set
open FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer.CurveFamily MeasureTheory
open FurtherProofs.InstantonKnot SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}

/-- **Coherent signs on the strip** exist, in frames that are standard near the edges. -/
theorem IsGenericDiagram.nonempty_stripSigns (hE : IsGenericDiagram E) {or : E.Orientations}
    (hor : IsCoordinateOrientation or) {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ}
    (hP : ∀ j, IsCollar (range (Sum.elim E.upper E.lower j)) w δ (P j) ∧
      IsSqueeze w δ (P j) (ν j))
    (hPd : ∀ i j, i ≠ j → zeroSign i = zeroSign j →
      Disjoint (P i '' {z | |z.im| < δ}) (P j '' {z | |z.im| < δ})) :
    Nonempty (StripSigns E or P ν δ) := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses E.isDiagram (a := E.lower)
    (b := E.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨F, hFe, hFα, hFβ, hF⟩ := exists_wideFrame hb ha (Duality.crosses_symm hab) hw hδ hP hPd
  have hx (x : E.Generator) : x.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) :=
    ⟨x.2.2, x.2.1⟩
  choose β₀ hβ₀ using fun a : {a : Fin (E.genus + 1 - 1) → ℝ // IsGeneric a} =>
    exists_isSliceTerm_diagI a.1
  obtain ⟨τ₀, hτ₀, hturn₀, μ, υ, hsign⟩ := hE.exists_isGreenLine hor hFe hFα hFβ hβ₀
  choose! Γ hΓ hdisc using hF
  let f (l : E.Generator × ℤ) : {a : Fin (E.genus + 1 - 1) → ℝ // IsGeneric a} :=
    ⟨shiftEnd l.2 (F.angle l.1), isGeneric_shiftEnd l.2 (F.isGeneric l.1 (hx l.1))⟩
  choose! β hβc hβ using fun ℓ (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) (l : E.Generator × ℤ) =>
    ((hΓ ℓ hℓ).isFramePath (hx l.1) l.2).exists_continuous_isSliceTerm_frameEnd (f l).1
  have : Nonempty (BorderFunction (SquarePaths (IntervalFunctions (E.genus + 1 - 1) 0 1))
    (SquarePaths (IntervalFunctions (E.genus + 1 - 1) 0 1))) := ⟨⟨fun _ => 0⟩⟩
  choose! τ hτ hframe hturn using fun ℓ (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) =>
    exists_isGreenLine_framed (F := F) (hτ₀.comp f) (fun l => (f l).2) (fun l => hβ₀ (f l))
      (fun l => (hΓ ℓ hℓ).isFramePath (hx l.1) l.2) (fun l _ => (hΓ ℓ hℓ).zero (hx l.1) l.2)
      fun l => hβ ℓ hℓ l 1
  refine ⟨{
    tori := F
    weight := μ
    parity := υ
    corner := Γ
    term := fun ℓ l => β ℓ l 1
    sign := τ
    isCornerFrame := hΓ _
    isSliceTerm := fun hℓ l => hβ _ hℓ l 1
    isGreenLine := hτ _
    framesTurnSigns := fun {ℓ} hℓ x y k m j => ?_
    parity_eq := fun q => (hsign q).1
    odd_levelSum := fun q => (hsign q).2.1
    exists_frame := fun {ℓ} hℓ {s x y n} q {u} hu {p _ z m} D {X} hX => ?_ }⟩
  · have hd (x : E.Generator) (k : ℤ) : FramesDifferBy (fun l => (f l).1) (fun l => Γ ℓ l.1 l.2)
        (movedTurn j) (x, j + k) (x, k) := fun σ _ s hs => by
      rw [(hΓ ℓ hℓ).endRotation_mul (hx x) _ σ hs, (hΓ ℓ hℓ).endRotation_mul (hx x) _ σ hs,
        movedTurn_add, mul_assoc _ (movedTurn k σ s)]
    have h1 := hturn ℓ hℓ (isFramePath_movedTurn j) (hd x k) (hd y m) ?_
    · rwa [funext (movedTurn_of_ge j (σ := 1) (by norm_num))] at h1
    · rw [funext (movedTurn_zero j)]
      exact hturn₀ (shiftEnd_add j k _).symm (shiftEnd_add j m _).symm
  obtain ⟨k, G, W, hG, hW, hW0, h3⟩ := hdisc ℓ hℓ D hX
  have h4 : f (x.1, 0) = ⟨F.angle x.1, F.isGeneric x.1 (hx x.1)⟩ := Subtype.ext (shiftEnd_zero _)
  have h5 : IsSliceTerm (frameEnd (Γ ℓ x.1 0 1) (f (x.1, 0)).1) (β ℓ (x.1, 0) 1) :=
    hβ ℓ hℓ (x.1, 0) 1
  rw [h4] at h5
  obtain ⟨Q, hQ, hQ'⟩ := exists_potential D.isOver_chartRep hG hW
    (hG.intertwines_frame D.isOver_chartRep hW (right_mem_Icc.2 zero_le_one))
  obtain ⟨h6, h7⟩ := hG.tendsto_isSliceTerm D.isOver_chartRep hW (isSliceTerm_pageStripTerm hQ) h5
    (hβ ℓ hℓ (y.1, k) 1)
  obtain ⟨h8, h9⟩ := (hsign q).2.2 hu D hG
  obtain ⟨h10, h11⟩ := hG.convergesAtEnd_frame D.isOver_chartRep hW
  refine ⟨k, _, Q, h8, h3, h10, h11, hQ, hQ', h6, h7,
    hframe ℓ hℓ D.isOver_chartRep hG (shiftEnd_zero _) rfl hW hW0 ?_⟩
  rw [h4, mul_comm (μ x.1 : ℤ)]
  exact h9

end SeibergWitten.HeegaardPlug
