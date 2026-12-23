import Canon.DefectTQFT.Proofs.RT.Surgery.Transport
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedSphere.Invariant
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph
import Canon.StandardForms.SkeinBaseChange.Recolour

/-!
# Circles in the product of the sphere and the circle

## Main results

* `QuantumGroup.TorusInfinite.isRecolouring_drawing`: a monoidal functor takes three circles over
  points of the sphere to the circles with the images of the colours.
* `QuantumGroup.TorusInfinite.exists_product`: the product of the sphere and the circle as a
  closed oriented manifold.
-/

open CategoryTheory MonoidalCategory StandardForms.SkeinBaseChange RibbonGraphB
open FurtherTheory.GraphTheory.MarkedSphere
open scoped Manifold ContDiff

noncomputable section

universe v u v' u'

namespace QuantumGroup.TorusInfinite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  (F : C ⥤ V) [F.Monoidal]

/-- Loops are recoloured by the images of their colours. -/
theorem mapDiagram_ofLoops {n : ℕ} {γ ν : Fin n → ℝ → ℝ × ℝ × ℝ} (h : IsLoopSystem γ ν)
    (col : Fin n → C) :
    mapDiagram F (Diagram.ofLoops h col) = Diagram.ofLoops h fun i => F.obj (col i) := by
  have h1 : mapColouring F (Diagram.ofLoops h col).colouring =
      (Diagram.ofLoops h fun i => F.obj (col i)).colouring :=
    congrArg (RibbonGraphB.Colouring.mk _) (funext fun c => c.elim0)
  unfold mapDiagram
  congr 1

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- The circles over the marked points are recoloured by the images of their colours. -/
theorem isRecolouring_drawing (A : Fin 3 → C)
    (ψ : CGP.Keychain.Space ≃ₘ^∞⟮𝓡∂ 3, I'⟯ M') (hψ : CGP.Keychain.orientation.Preserves o' ψ) :
    IsRecolouring F ((drawing A).graph.mapDiffeomorph ψ hψ)
      ((drawing fun i => F.obj (A i)).graph.mapDiffeomorph ψ hψ) := by
  have h : mapDrawing F ((drawing A).mapDiffeomorph ψ hψ) =
      (drawing fun i => F.obj (A i)).mapDiffeomorph ψ hψ :=
    Subtype.ext (Prod.ext (mapDiagram_ofLoops F CGP.Keychain.loops.isLoopSystem.tail A) rfl)
  exact .inr ⟨(drawing A).mapDiffeomorph ψ hψ, InManifold.Drawing.mapDiffeomorph_graph _ ψ hψ,
    (congrArg InManifold.Drawing.graph h).trans (InManifold.Drawing.mapDiffeomorph_graph _ ψ hψ)⟩

/-- The product of the sphere and the circle, charted over space. -/
theorem exists_product : ∃ (M : BordismB.ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
    (ψ : CGP.Keychain.Space ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ M.carrier),
      CGP.Keychain.orientation.Preserves M.orientation ψ := by
  have : BoundarylessManifold (𝓡∂ 3) CGP.Keychain.Space :=
    CGP.Keychain.ofProd.boundarylessManifold (by simp)
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one)
  exact ⟨{ carrier := Manifold.OverEuclidean 3 CGP.Keychain.Space
           orientation := Manifold.OverEuclidean.orientation 3 CGP.Keychain.orientation },
    (CGP.Keychain.ofProd.trans (Manifold.OverEuclidean.diffeomorph 3 _ ∞)).surjective.connectedSpace
      (CGP.Keychain.ofProd.trans (Manifold.OverEuclidean.diffeomorph 3 _ ∞)).continuous,
    Manifold.OverEuclidean.diffeomorph 3 _ ∞, Manifold.ModelChange.preserves_equiv _ _ _⟩

end QuantumGroup.TorusInfinite
