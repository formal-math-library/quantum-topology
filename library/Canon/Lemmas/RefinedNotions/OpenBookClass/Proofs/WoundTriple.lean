/-
The diagrams of the wound triple of a frame of a surgery on a binding.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.CarriedFrame
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PlacedTriple
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.BumpProduct

/-!
# The diagrams of the wound triple of a frame

A frame of the surface of a surgery on a binding has a triple of families of circles: the lower
circles, the wound family and the cores.  When no sphere passes through the crossings, two pairs of
them, with any data, are diagrams of the surgered manifold and of the manifold of the binding.
Every frame can be carried to a surface without such spheres.

## Main definitions

* `RefinedNotions.OpenBookClass.woundDiagram`, `RefinedNotions.OpenBookClass.coreDiagram`: the diagrams.

## Main results

* `RefinedNotions.OpenBookClass.exists_isGeneric_transport`: surfaces without spheres.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.ContactClass
open FurtherTheory.FloerNaturality (MarkedSurface)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

section Generic

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- **Surfaces without spheres.**  A frame can be carried to a Riemann surface on which no sphere
passes through the crossings of the lower circles with the wound family and with the cores, nor
through any given points. -/
theorem exists_isGeneric_transport (F : WindingFrame S d) {n : ℕ} (hn : 0 < n) {Z : Set S}
    (hZ : Z.Finite) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T) (_ : RiemannSurface T)
      (_ : Nonempty T) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
      (hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det), IsGenericAt d φ Z ∧
        ∀ (w : T) (hw : w ∉ circleSet (F.transport φ hφ).lower ∪
          circleSet ((F.transport φ hφ).wound (bumpShift n)) ∪ circleSet (F.transport φ hφ).core),
          IsGeneric ((F.transport φ hφ).bumpTriple n hw) (.refl _) := by
  have hcr := fun j (hj : (0 : Fin 3) ≠ j) =>
    (F.bumpTriple n (F.bumpPoint_notMem (j := 0) hn)).finite_inter hj
  obtain ⟨T, _, _, _, _, φ, hφ, hgen⟩ :=
    FloerTheory.GradingDefect.exists_diffeomorph_generic_of_isOfType F.isOfType
      (((hcr 1 (by decide)).union (hcr 2 (by decide))).union hZ)
  refine ⟨T, _, _, _, ‹_›, φ, hφ, fun a b ha hab => hgen a b ha fun i j =>
    (hab i j).trans subset_union_right, fun w hw j hj => ?_⟩
  have hwd := wound_transport F φ hφ (isShift_bumpShift n)
  have key : ∀ b : Fin d → Circle → S, circleSet F.lower ∩ circleSet b ⊆ _ → _ := fun b hb =>
    hgen F.lower b F.isCurveFamily_lower.disjoint fun i k => (inter_subset_inter
      (subset_iUnion (fun i => range (F.lower i)) i) (subset_iUnion (fun k => range (b k)) k)).trans
        hb
  fin_cases j
  · exact absurd rfl hj
  · have h := key (F.wound (bumpShift n)) (subset_union_left.trans subset_union_left)
    rw [← hwd] at h
    exact h
  · exact key F.core (subset_union_right.trans subset_union_left)

end Generic

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  (hF : B.IsFrame F) {N : ℕ} (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N)
  {A : C(B.Surface, Circle)} (hA : IsFrameAngle F (Fin.last B.number) A) {n j : ℕ} (hj : 0 < j)
  (hjn : j + 1 < n)
  {hw : F.bumpPoint n j ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
  (hgen : IsGeneric (F.bumpTriple n hw) (.refl _)) (Δ : MultiAnalyticData (F.bumpTriple n hw))

/-- The diagram of the surgered manifold: the lower circles and the wound family. -/
abbrev woundDiagram : AnalyticDiagram (-S.result.orientation) :=
  surgeredDiagram (hF.isTurnedTriple_bump htip hN hA hj hjn hw).1
    (hF.isTurnedTriple_bump htip hN hA hj hjn hw).2.1 hgen Δ

/-- The diagram of the manifold of the binding: the lower circles and the cores. -/
abbrev coreDiagram : AnalyticDiagram (-X.orientation) :=
  baseDiagram (hF.isTurnedTriple_bump htip hN hA hj hjn hw).1
    (hF.isTurnedTriple_bump htip hN hA hj hjn hw).2.2.1 hgen Δ

end RefinedNotions.OpenBookClass

end
