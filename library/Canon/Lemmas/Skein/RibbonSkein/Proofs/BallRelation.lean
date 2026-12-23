/-
The skein relations of ribbon graphs are the relations in oriented balls.
-/
import Canon.Lemmas.Skein.RibbonSkein.CubeRelation
import Canon.Lemmas.Skein.RibbonSkein.Proofs.DiagramIsotopy

/-!
# Relations of ribbon graphs in oriented balls

Ribbon graphs that agree outside an oriented ball and show in it ribbon diagrams with the same
ends satisfy the relations of the values of these diagrams. The ends may lie anywhere on the
bottom and on the top of the ball.

## Main results

* `RibbonSkein.exists_isRelationInstance_iff_evaluation`: up to isotopy, the instances of the skein
  relation are the relations in oriented balls.
* `RibbonSkein.exists_isRelationInstance_iff`: the same with the values of the pieces written out.
* `RibbonSkein.relations_eq`: the skein module is the free module on the isotopy classes of ribbon
  graphs, divided by all relations in oriented balls.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FurtherNotions.RibbonIsotopy
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V} {o : Manifold.Orientation I M}

/-- **The skein relations are the relations in oriented balls.** Let `F` be the functor of
Reshetikhin and Turaev on the ribbon graphs in the cube, `FurtherNotions.RibbonIsotopy.evaluation`. Up
to isotopy of the graphs, the instances of the skein relation are the families of ribbon graphs
`T i` that agree outside an oriented ball, the cube `β`, and show in it any ribbon graphs `P i` with
the same ends, anywhere on the bottom and on the top, and with `∑ i, c i • F(P i) = 0`. -/
theorem exists_isRelationInstance_iff_evaluation (hθ : TensorCat.IsRibbon θ) {n : ℕ}
    (c : Fin n → k) (T : Fin n → InManifold V o) :
    (∃ (T' : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M)
      (X Y : FreeMonoidalCategory (V × Bool)) (D : Fin n → RibbonDiagramB V X Y),
      (∀ i, EmbeddedRibbonGraph.Isotopic (T i) (T' i)) ∧ IsRelationInstance θ o c T' β D) ↔
    ∃ (T' : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M) (A B : Boundary V)
      (P : Fin n → Diagram A B), (∀ i, EmbeddedRibbonGraph.Isotopic (T i) (T' i)) ∧
        IsOrientedCube o β ∧
        (∀ i j, ManifoldFigure.part (T' i).figure (β '' Icc 0 1)ᶜ =
          ManifoldFigure.part (T' j).figure (β '' Icc 0 1)ᶜ) ∧
        (∀ i, ManifoldFigure.part (T' i).figure (β '' Icc 0 1) = Figure.image I β (P i).figure) ∧
        ∑ i, c i • (evaluation k hθ).map ((P i).hom k) = 0 := by
  obtain ⟨u, hu⟩ := exists_evaluation_map_drawn k hθ
  refine ⟨?_, ?_⟩
  · rintro ⟨T', β, X, Y, D, hT, -, hβ, hout, hin, h⟩
    choose E hE using fun i => (D i).isDrawn
    refine ⟨T', β, _, _, E, hT, hβ, hout, fun i => by rw [hE]; exact hin i, ?_⟩
    refine sum_smul_eq_zero_of_conj c (u X).symm (u Y).symm (a := 𝟙 _) (b := 𝟙 _) (fun i => ?_) h
    rw [hu X Y (D i) (E i) (hE i)]
    simp
  · rintro ⟨T', β, A, B, P, hT, hβ, hout, hin, h⟩
    obtain ⟨X, Y, L, R, D, Q, hPQ, hQ, hD⟩ := Diagram.exists_rowStacks hu c P h
    choose T'' hT' hin' hout' using fun i => exists_isotopic_of_isDeformableTo hβ (hPQ i) (hin i)
    exact ⟨T'', β ∘ slab, X, Y, D, fun i => (hT i).trans (hT' i),
      isRelationInstance_of_stack hθ hβ c T'' L R D (fun i => by rw [hin', hQ])
        (fun i j => by rw [hout', hout', hout i j]) hD⟩

variable (o) in
/-- **The skein relations are the relations in oriented balls**, with the values written out. Let
`F` be the functor of Reshetikhin and Turaev on the ribbon graphs in the cube,
`FurtherNotions.RibbonIsotopy.evaluation`. Up to isomorphisms that depend on the ends alone, it takes
every drawing of an expression in elementary graphs to the value of the expression; this determines
it, since every ribbon graph in the cube deforms into such a drawing. Up to isotopy of the graphs,
the instances of the skein relation are the families of ribbon graphs `T i` that agree outside an
oriented ball, the cube `β`, and show in it any ribbon graphs `P i` with the same ends, anywhere on
the bottom and on the top, and with `∑ i, c i • F(P i) = 0`. -/
theorem exists_isRelationInstance_iff (hθ : TensorCat.IsRibbon θ) :
    ∃ (F : RibbonCat k V ⥤ V)
      (u : ∀ X, F.obj (RibbonDiagramB.boundary X) ≅ RibbonDiagramB.obj X),
      (∀ (X Y : FreeMonoidalCategory (V × Bool)) (D : RibbonDiagramB V X Y)
        (E : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
        E.figure = D.figure →
          F.map (E.hom k) = (u X).hom ≫ RibbonDiagramB.eval θ D ≫ (u Y).inv) ∧
      ∀ {n : ℕ} (c : Fin n → k) (T : Fin n → InManifold V o),
        (∃ (T' : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M)
          (X Y : FreeMonoidalCategory (V × Bool)) (D : Fin n → RibbonDiagramB V X Y),
          (∀ i, EmbeddedRibbonGraph.Isotopic (T i) (T' i)) ∧ IsRelationInstance θ o c T' β D) ↔
        ∃ (T' : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M) (A B : Boundary V)
          (P : Fin n → Diagram A B), (∀ i, EmbeddedRibbonGraph.Isotopic (T i) (T' i)) ∧
            IsOrientedCube o β ∧
            (∀ i j, ManifoldFigure.part (T' i).figure (β '' Icc 0 1)ᶜ =
              ManifoldFigure.part (T' j).figure (β '' Icc 0 1)ᶜ) ∧
            (∀ i, ManifoldFigure.part (T' i).figure (β '' Icc 0 1) =
              Figure.image I β (P i).figure) ∧
            (∑ i, c i • F.map ((P i).hom k) : F.obj A ⟶ F.obj B) = 0 := by
  obtain ⟨u, hu⟩ := exists_evaluation_map_drawn k hθ
  exact ⟨_, u, hu, exists_isRelationInstance_iff_evaluation hθ⟩

variable (o) in
/-- **The skein module is the quotient by all relations in oriented balls.** The elements by which
the free module on the isotopy classes of ribbon graphs is divided are the sums `∑ i, c i • [T i]`
for ribbon graphs `T i` that agree outside an oriented ball, the cube `β`, and show in it any ribbon
graphs `P i` with the same ends, anywhere on the bottom and on the top, such that the functor of
Reshetikhin and Turaev takes `∑ i, c i • P i` to zero. -/
theorem relations_eq (hθ : TensorCat.IsRibbon θ) :
    relations (k := k) θ o =
      {x | ∃ (n : ℕ) (c : Fin n → k) (T : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M)
        (A B : Boundary V) (P : Fin n → Diagram A B), IsOrientedCube o β ∧
          (∀ i j, ManifoldFigure.part (T i).figure (β '' Icc 0 1)ᶜ =
            ManifoldFigure.part (T j).figure (β '' Icc 0 1)ᶜ) ∧
          (∀ i, ManifoldFigure.part (T i).figure (β '' Icc 0 1) = Figure.image I β (P i).figure) ∧
          ∑ i, c i • (evaluation k hθ).map ((P i).hom k) = 0 ∧
          x = ∑ i, Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (c i)} := by
  have hmk : ∀ {n : ℕ} (c : Fin n → k) {T T' : Fin n → InManifold V o},
      (∀ i, EmbeddedRibbonGraph.Isotopic (T i) (T' i)) →
        ∑ i, Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (c i) =
          ∑ i, Finsupp.single (EmbeddedRibbonGraph.Class.mk (T' i)) (c i) := fun c T T' h =>
    Finset.sum_congr rfl fun i _ => congrArg (Finsupp.single · (c i)) (Quotient.sound (h i))
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨n, c, T, β, X, Y, D, hD, rfl⟩
    obtain ⟨T', β', A, B, P, hT, hβ, hout, hin, h⟩ :=
      (exists_isRelationInstance_iff_evaluation hθ c T).1
        ⟨T, β, X, Y, D, fun i => .refl _, hD⟩
    exact ⟨n, c, T', β', A, B, P, hβ, hout, hin, h, hmk c hT⟩
  · rintro ⟨n, c, T, β, A, B, P, hβ, hout, hin, h, rfl⟩
    obtain ⟨T', β', X, Y, D, hT, hD⟩ := (exists_isRelationInstance_iff_evaluation hθ c T).2
      ⟨T, β, A, B, P, fun i => .refl _, hβ, hout, hin, h⟩
    exact ⟨n, c, T', β', X, Y, D, hD, hmk c hT⟩

end RibbonSkein

end
