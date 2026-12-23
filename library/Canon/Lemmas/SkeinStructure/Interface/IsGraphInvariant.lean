/-
The clauses of the invariant of a coloured ribbon graph in a closed manifold.
-/
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction
import Canon.ReshetikhinTuraev.GraphTQFT

/-!
# The clauses of the graph invariant

The parts of `ReshetikhinTuraev.IsGraphInvariant` that proofs use, and its introduction from a
surgery presentation with the values of its colourings.  Proofs reach the definition only
through these.  Likewise for the clauses of `ReshetikhinTuraev.IsGraphTQFT`.

## Main results

* `SkeinStructure.IsGraphInvariant.exists_presentation`: the presentation behind an invariant.
* `SkeinStructure.IsGraphInvariant.of_presentation`: an invariant from a presentation.
* `SkeinStructure.IsGraphInvariant.iff_weightless`: the dependence on the weight.
* `SkeinStructure.IsGraphInvariant.congr_figure`: the invariant depends only on the figure.
-/

open CategoryTheory MonoidalCategory Metric
open ReshetikhinTuraev (IsGraphInvariant surgeryFactor anomalyFactor)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace SkeinStructure.IsGraphInvariant

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {T T' : RibbonGraphB.InManifold C o} {n : ℤ} {z : k}

/-- An invariant is only one of a modular category. -/
theorem isModular (hz : IsGraphInvariant k θ D T n z) : TensorCat.IsModular k θ :=
  hz.1.1

/-- An invariant needs simple objects with scalar endomorphisms only. -/
theorem isSimpleObject (hz : IsGraphInvariant k θ D T n z) (X : C) (hX : Simple X) :
    IsSimpleObject k X :=
  hz.1.2 X hX

/-- The parameter of an invariant is a square root of the dimension. -/
theorem sq_eq (hz : IsGraphInvariant k θ D T n z) : D ^ 2 = TensorCat.premodularDim k θ :=
  hz.2.1

/-- An invariant is the anomaly factor times the surgery formula on a presentation with the values
of its colourings. -/
theorem exists_presentation (hz : IsGraphInvariant k θ D T n z) :
    ∃ (_ : Fintype (TensorCat.SimpleClass C)) (m : ℕ)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (Tb : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
        RibbonGraphB.Boundary.empty)
      (κ : Fin m → Fin Λ.graph.ribbons) (F : (Fin m → TensorCat.SimpleClass C) → k),
      CGP.IsSurgeryPresentation Tb φ Λ κ T ∧
      (∀ col : Fin m → TensorCat.SimpleClass C, ∃ Λ' G,
        Λ.IsRecolouring κ (fun j => (col j).out) Λ' ∧ Λ'.IsPresentedBy G ∧
          RibbonDiagramB.eval θ G = F col • 𝟙 (𝟙_ C)) ∧
      z = anomalyFactor k θ D n * (surgeryFactor k θ D ((L.linkingMatrix fun j =>
            (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m *
          ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * F col) :=
  hz.2.2

/-- Without weight the anomaly factor is `1`. -/
theorem anomalyFactor_zero : anomalyFactor k θ D 0 = 1 :=
  zpow_zero _

/-- An invariant at weight `n` is the anomaly factor times one at weight `0`. -/
theorem iff_weightless : IsGraphInvariant k θ D T n z ↔
    ∃ z₀, IsGraphInvariant k θ D T 0 z₀ ∧ z = anomalyFactor k θ D n * z₀ := by
  refine ⟨fun hz => ?_, ?_⟩
  · obtain ⟨hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, hz'⟩ := exists_presentation hz
    exact ⟨_, ⟨hz.1, hz.2.1, hfin, m, L, Tb, φ, Λ, κ, F, hP, hF,
      by rw [anomalyFactor_zero, one_mul]⟩, hz'⟩
  · rintro ⟨z₀, hz, rfl⟩
    obtain ⟨hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, hz'⟩ := exists_presentation hz
    exact ⟨hz.1, hz.2.1, hfin, m, L, Tb, φ, Λ, κ, F, hP, hF,
      by rw [hz', anomalyFactor_zero, one_mul]⟩

/-- The surgery formula on a presentation with the values of its colourings is an invariant. -/
theorem of_presentation (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    [Fintype (TensorCat.SimpleClass C)] {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    {κ : Fin m → Fin Λ.graph.ribbons} (F : (Fin m → TensorCat.SimpleClass C) → k)
    (hP : CGP.IsSurgeryPresentation Tb φ Λ κ T)
    (hF : ∀ col : Fin m → TensorCat.SimpleClass C, ∃ Λ' G,
      Λ.IsRecolouring κ (fun j => (col j).out) Λ' ∧ Λ'.IsPresentedBy G ∧
        RibbonDiagramB.eval θ G = F col • 𝟙 (𝟙_ C)) :
    IsGraphInvariant k θ D T 0 (surgeryFactor k θ D ((L.linkingMatrix fun j =>
        (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m *
      ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * F col) :=
  ⟨⟨hmod, hS⟩, hD, inferInstance, m, L, Tb, φ, Λ, κ, F, hP, hF,
    by rw [anomalyFactor_zero, one_mul]⟩

/-- Graphs with one figure have the same invariants. -/
theorem congr_figure (hz : IsGraphInvariant k θ D T n z) (h : T'.figure = T.figure) :
    IsGraphInvariant k θ D T' n z := by
  obtain ⟨hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, hz'⟩ := exists_presentation hz
  exact ⟨hz.1, hz.2.1, hfin, m, L, Tb, φ, Λ, κ, F,
    ⟨hP.1, hP.2.1, hP.2.2.1, h.trans hP.2.2.2⟩, hF, hz'⟩

/-- At weight `0` an invariant is the surgery formula. -/
theorem exists_presentation_zero (hz : IsGraphInvariant k θ D T 0 z) :
    ∃ (_ : Fintype (TensorCat.SimpleClass C)) (m : ℕ)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (Tb : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
        RibbonGraphB.Boundary.empty)
      (κ : Fin m → Fin Λ.graph.ribbons) (F : (Fin m → TensorCat.SimpleClass C) → k),
      CGP.IsSurgeryPresentation Tb φ Λ κ T ∧
      (∀ col : Fin m → TensorCat.SimpleClass C, ∃ Λ' G,
        Λ.IsRecolouring κ (fun j => (col j).out) Λ' ∧ Λ'.IsPresentedBy G ∧
          RibbonDiagramB.eval θ G = F col • 𝟙 (𝟙_ C)) ∧
      z = surgeryFactor k θ D ((L.linkingMatrix fun j =>
            (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m *
          ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * F col := by
  obtain ⟨hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, hz'⟩ := exists_presentation hz
  exact ⟨hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, by rwa [anomalyFactor_zero, one_mul] at hz'⟩

end SkeinStructure.IsGraphInvariant

namespace SkeinStructure.IsGraphTQFT

open DGGPR BordismB
open ReshetikhinTuraev (IsGraphTQFT IsUniversalConstruction)

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- A field theory gives a connected closed cobordism the anomaly factor of its weight times the
invariant at weight `0` of its graph. -/
theorem closed_weightless (h : IsGraphTQFT k θ D obj map μ u)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : ConnectedSpace X.toBordismB.carrier) :
    ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
      (∃ z, IsGraphInvariant k θ D T 0 z) ∧ ∀ z, IsGraphInvariant k θ D T 0 z →
        u.hom ≫ map X ≫ u.inv =
          (anomalyFactor k θ D X.weight * z) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := h.2.2 X hX
  obtain ⟨z₀, hz₀, -⟩ := SkeinStructure.IsGraphInvariant.iff_weightless.1 hz
  exact ⟨T, hT, ⟨z₀, hz₀⟩, fun w hw =>
    hval _ (SkeinStructure.IsGraphInvariant.iff_weightless.2 ⟨w, hw, rfl⟩)⟩

/-- The number of a closed cobordism read at `1` is its map. -/
theorem map_closed_eq (map' : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k)) :
    map' = map'.hom (1 : k) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp

/-- A functor with spanning fillings and separating cobordisms that gives every connected closed
cobordism the anomaly factor times the invariant at weight `0` is a field theory. -/
theorem intro_weightless (hfun : IsGraphFunctor obj map μ u)
    (hspan : ∀ S : DecoratedSurface C, Submodule.span k (Set.range fun
      M : DecoratedCobordism DecoratedSurface.empty S => (u.hom ≫ map M).hom (1 : k)) = ⊤)
    (hsep : ∀ (S : DecoratedSurface C) (x : obj S),
      (∀ N : DecoratedCobordism S DecoratedSurface.empty, (map N).hom x = 0) → x = 0)
    (hval : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, ConnectedSpace X.toBordismB.carrier →
      ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
        (∃ z, IsGraphInvariant k θ D T 0 z) ∧ ∀ z, IsGraphInvariant k θ D T 0 z →
          u.hom ≫ map X ≫ u.inv =
            (anomalyFactor k θ D X.weight * z) • 𝟙 (𝟙_ (ModuleCat.{v} k))) :
    IsGraphTQFT k θ D obj map μ u := by
  refine ⟨hfun, SkeinStructure.GraphBasis.IsUniversalConstruction.intro hfun
    (fun X => map_closed_eq (u.hom ≫ map X ≫ u.inv)) hspan hsep, fun X hX => ?_⟩
  obtain ⟨T, hT, ⟨z, hz⟩, h⟩ := hval X hX
  refine ⟨T, hT, ⟨_, SkeinStructure.IsGraphInvariant.iff_weightless.2 ⟨z, hz, rfl⟩⟩,
    fun w hw => ?_⟩
  obtain ⟨w₀, hw₀, rfl⟩ := SkeinStructure.IsGraphInvariant.iff_weightless.1 hw
  exact h w₀ hw₀

end SkeinStructure.IsGraphTQFT

end
