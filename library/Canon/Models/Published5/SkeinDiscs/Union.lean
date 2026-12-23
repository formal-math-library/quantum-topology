import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Family
import Canon.Lemmas.RibbonGraph.Surface.StackSupport

/-!
# Diagrams and functors on products

## Main results

* `Published5.SkeinDiscs.Test.heq_map_pi`: functors on products and equality in each variable.
* `Published5.SkeinDiscs.Test.exists_figure_iSup`: diagrams without common points form one diagram.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace RibbonGraphB
open scoped ContDiff Topology Manifold

universe v u

namespace Published5.SkeinDiscs.Test

/-- A functor on a product respects equality of arrows in each variable. -/
theorem heq_map_pi {ι : Type*} {D : ι → Type*} [∀ i, Category (D i)] {E : Type*} [Category E]
    (J : (∀ i, D i) ⥤ E) {P Q P' Q' : ∀ i, D i} (f : P ⟶ Q) (f' : P' ⟶ Q') (hP : ∀ i, P i = P' i)
    (hQ : ∀ i, Q i = Q' i) (h : ∀ i, HEq (f i) (f' i)) : HEq (J.map f) (J.map f') := by
  obtain rfl : P = P' := funext hP
  obtain rfl : Q = Q' := funext hQ
  obtain rfl : f = f' := funext fun i => eq_of_heq (h i)
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- Diagrams without common points form one diagram. -/
theorem exists_figure_iSup : ∀ {n : ℕ} {A B : Fin n → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (T : ∀ i, SurfaceDiagram U (A i) (B i))
    (_ : Pairwise fun i j => Disjoint (T i).support (T j).support)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (_ : X.pts = ⋃ i, (A i).pts)
    (_ : Y.pts = ⋃ i, (B i).pts), ∃ D : SurfaceDiagram U X Y, D.figure = ⨆ i, (T i).figure
  | 0, A, B, T, _, X, Y, hX, hY => by
    obtain rfl : X = Y := SurfaceBoundary.ext_pts
      ((hX.trans (iUnion_of_empty _)).trans (hY.trans (iUnion_of_empty _)).symm)
    refine ⟨.verticals X, (SurfaceDiagram.isVertical_verticals _).trans ?_⟩
    rw [iSup_of_empty]
    refine Prod.ext (eq_empty_of_forall_notMem ?_) rfl
    rintro z ⟨a, ha, -⟩
    rw [hX, iUnion_of_empty] at ha
    exact ha
  | n + 1, A, B, T, hT, X, Y, hX, hY => by
    have hs : ∀ (A : Fin (n + 1) → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
        (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C), X.pts = ⋃ i, (A i).pts →
          ∃ X' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
            X'.pts = ⋃ i : Fin n, (A i.succ).pts := fun A X hX => by
      have h : (⋃ i : Fin n, (A i.succ).pts) ⊆ X.pts :=
        (iUnion_subset fun i : Fin n => subset_iUnion (fun i => (A i).pts) i.succ).trans hX.superset
      exact ⟨⟨_, X.finite.subset h, fun a ha => X.mem_surface a (h ha),
        fun a ha => X.framing_ne_zero a (h ha),
        fun a ha b hb => X.position_injective a (h ha) b (h hb)⟩, rfl⟩
    obtain ⟨X', hX'⟩ := hs A X hX
    obtain ⟨Y', hY'⟩ := hs B Y hY
    obtain ⟨D, hD⟩ := exists_figure_iSup (fun i => T i.succ)
      (hT.comp_of_injective (Fin.succ_injective n)) hX' hY'
    refine ⟨(T 0).union D ?_ ?_ ?_, ?_⟩
    · have h : D.support = ⋃ i : Fin n, (T i.succ).support := by
        simp only [SurfaceDiagram.support_eq_figure, hD, Prod.fst_iSup, Prod.snd_iSup,
          iSup_eq_iUnion, image_iUnion, biUnion_iUnion, iUnion_union_distrib]
      rw [h]
      exact disjoint_iUnion_right.2 fun i => hT (Fin.succ_ne_zero i).symm
    · rw [hX, hX']
      exact iSup_fin_succ fun i => (A i).pts
    · rw [hY, hY']
      exact iSup_fin_succ fun i => (B i).pts
    · rw [SurfaceDiagram.figure_union, hD]
      exact (iSup_fin_succ fun i => (T i).figure).symm

end Published5.SkeinDiscs.Test
