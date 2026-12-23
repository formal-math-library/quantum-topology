/-
The wound triple of a book as a handle triple.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.CarriedIndex
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundHandle
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.CoreClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameReflection
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateTop
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.CoreDifferential
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# The wound triple of a book as a handle triple

On the surface of a surgery on the binding of an open book the longitude is wound along the
meridian and back.  If the manifold of the book is a rational homology sphere, the lower circles,
the wound family and the cores are a handle triple.  The distinguished point of the wound family and
the cores has torsion on every frame.

## Main results

* `RefinedNotions.OpenBookClass.isHandleTriple_book`: the handle triple.
* `RefinedNotions.OpenBookClass.isTorsionGenerator_wound`: the distinguished point.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
  FurtherProofs.ContactClass FurtherProofs.OpenBook
open SingularHomology (integralH1)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- **The distinguished point has torsion**: a loop of discs of the wound family and the cores has
as index twice its multiplicity at the basepoint. -/
theorem isTorsionGenerator_wound {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d n : ℕ} {F : WindingFrame S d} {w : S}
    (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)
    (hwb : w ∈ F.band F.μ '' {p | |p.2| < 1}) :
    IsTorsionGenerator (range ∘ F.wound (bumpShift n)) (range ∘ F.core) w
      ⟨_, F.woundTheta_mem (bumpShift n)⟩ := by
  obtain ⟨m, em, G, hG, -⟩ := F.exists_isOnceCrossed_bump (hw := hw) hwb
  obtain ⟨T, -, hq, hq', -, -, hch, -⟩ := hG.exists_lensTable rfl
  have hne : ∀ c ∉ range Sum.inl, ∀ k, T.quarter c k = none := by
    rintro (c | ⟨⟩) hc <;> [exact absurd ⟨c, rfl⟩ hc; exact hq']
  intro φ μ r hμ hr
  simpa using index_eq_lowerCount (D := (F.bumpTriple n hw).pair 1 2 (by decide))
    (x := ⟨_, F.woundTheta_mem (bumpShift n)⟩) (y := ⟨_, F.woundTheta_mem (bumpShift n)⟩)
    Sum.inl_injective hq hne rfl hch (0 : Fin 1) hμ hr

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {n j : ℕ}

/-- **The wound triple of a book is a handle triple**, if the manifold of the book is a rational
homology sphere. -/
theorem isHandleTriple_book (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hX : Finite (integralH1 X.carrier)) (hF : B.IsFrame F) (hn : 1 < n) (hj : j < n) :
    IsHandleTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n j) F.μ := by
  obtain ⟨A, c, hAρ, hA⟩ := B.exists_angle hρ
  obtain ⟨σ, hσ⟩ := hF.exists_isBandAngle hρ hAρ
  have hA := (hA F hF).1
  obtain ⟨b, f, hf⟩ := hσ.exists_isFibreFunction hA (isShift_bumpShift n) fun t ht =>
    bumpShift_eq_zero n ht
  have hw := F.bumpPoint_notMem hj
  have hT : IsPointedTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n j) :=
    FurtherTheory.FloerNaturality.isPointedTriple_curve (D := F.bumpTriple n hw) (i := 0) (j := 1)
      (l := 2) rfl (0 : Fin 1) (by decide) (by decide) (by decide)
  refine isHandleTriple_wound hn hT hA hf ?_
  have hD := hF.isComplexHeegaardDiagram_core (w := F.bumpPoint n j) fun h =>
    hw (h.elim (fun h => Or.inl (Or.inl h)) Or.inr)
  have hH := hD.isPointed.isHeegaardDiagram
  have : ConnectedSpace X.carrier := hH.isHeegaardSplitting.connectedSpace
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine (FloerTheory.GradingAgreement.finite_abelianization_iff_det_ne_zero hH
    hD.complexStructure.isEmbedding hD.complexStructure.range_eq hT.2.1 hT.2.2.2.1
    hT.2.2.2.2.2.1 (fun _ => rfl) (fun _ => rfl) X.basepoint).1 ?_
  exact Finite.of_equiv _ ((Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv X.basepoint).symm.toEquiv.trans Additive.toMul)

end RefinedNotions.OpenBookClass

end
