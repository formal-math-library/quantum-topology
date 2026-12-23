/-
The relations of ribbon graphs in closed balls are skein relations.
-/
import Canon.Lemmas.Skein.RibbonSkein.Proofs.BallPieces
import Canon.Lemmas.Skein.RibbonSkein.Proofs.BallRelation

/-!
# Skein relations in closed balls

Ribbon graphs that agree outside a smoothly embedded closed ball of an oriented 3-manifold satisfy
the linear relations between the values of their pieces in the ball.

## Main results

* `RibbonSkein.exists_isRelationInstance_of_ball`: up to isotopy, the relations in closed balls are
  instances of the skein relation.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **The relations in closed balls are skein relations.** Let `F` be the functor of Reshetikhin
and Turaev, given by its values on drawings as in `RibbonSkein.exists_isRelationInstance_iff`. Let
ribbon graphs `T i` agree outside a closed ball, the image under `ψ` of the unit ball, with no
coupon on its boundary sphere. Their pieces in the ball lie in an oriented cube `β`, which holds
besides them only pieces of the ribbons that all the graphs share. Ambient isotopies that are
constant outside the cube make the pieces there diagrams `P i` from nothing to one boundary `A`, so
that `F (P i)` is the value of the piece of `T i`. Whenever `∑ i, c i • F (P i) = 0`, graphs
isotopic to the `T i` form an instance of the skein relation. -/
theorem exists_isRelationInstance_of_ball (o : Manifold.Orientation I M)
    (hθ : TensorCat.IsRibbon θ) :
    ∃ (F : RibbonCat k V ⥤ V)
      (u : ∀ X, F.obj (RibbonDiagramB.boundary X) ≅ RibbonDiagramB.obj X),
      (∀ (X Y : FreeMonoidalCategory (V × Bool)) (D : RibbonDiagramB V X Y)
        (E : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
        E.figure = D.figure →
          F.map (E.hom k) = (u X).hom ≫ RibbonDiagramB.eval θ D ≫ (u Y).inv) ∧
      ∀ {ψ : EuclideanSpace ℝ (Fin 3) → M},
        IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ → InjOn ψ (closedBall 0 1) →
        ∀ {n : ℕ} (T : Fin n → InManifold V o),
        (∀ i j, ManifoldFigure.part (T i).figure (ψ '' ball 0 1)ᶜ =
          ManifoldFigure.part (T j).figure (ψ '' ball 0 1)ᶜ) →
        (∀ i, ∀ w ∈ (T i).figure.2, Disjoint (range w.1) (ψ '' sphere 0 1)) →
        ∃ (β : ℝ × ℝ × ℝ → M) (A : Boundary V) (P : Fin n → Diagram Boundary.empty A)
          (Φ : Fin n → ℝ → M → M) (T' : Fin n → InManifold V o), IsOrientedCube o β ∧
          (∀ i, (T i).support ∩ ψ '' ball 0 1 ⊆ β '' Icc 0 1) ∧
          (∀ i, ∀ w ∈ (T i).figure.2, (range w.1 ∩ β '' Icc 0 1).Nonempty →
            range w.1 ⊆ ψ '' ball 0 1) ∧
          (∀ i, EmbeddedRibbonGraph.IsAmbientIsotopy (Φ i) (T i) (T' i) ∧
            (∀ t, ∀ x ∉ β '' Icc 0 1, Φ i t x = x) ∧
            ManifoldFigure.part (T' i).figure (β '' Icc 0 1) = Figure.image I β (P i).figure) ∧
          ∀ c : Fin n → k,
            (∑ i, c i • F.map ((P i).hom k) : F.obj Boundary.empty ⟶ F.obj A) = 0 →
            ∃ (T'' : Fin n → InManifold V o) (β' : ℝ × ℝ × ℝ → M)
              (X Y : FreeMonoidalCategory (V × Bool)) (D : Fin n → RibbonDiagramB V X Y),
              (∀ i, EmbeddedRibbonGraph.Isotopic (T i) (T'' i)) ∧
                IsRelationInstance θ o c T'' β' D := by
  obtain ⟨F, u, hF, h⟩ := exists_isRelationInstance_iff (k := k) o hθ
  refine ⟨F, u, hF, fun {ψ} hψ hinj {n} T hout hsq => ?_⟩
  obtain ⟨β, A, P, Φ, T', hβ, hK, hc, hΦ, hout'⟩ := exists_ballDiagrams hψ hinj T hout hsq
  exact ⟨β, A, P, Φ, T', hβ, hK, hc, hΦ, fun c hP => (h c T).2 ⟨T', β, _, A, P,
    fun i => (hΦ i).1.isotopic, hβ, hout', fun i => (hΦ i).2.2, hP⟩⟩

end RibbonSkein

end
