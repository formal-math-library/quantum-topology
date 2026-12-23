import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressibleStep
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InitialLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.NotInjectiveStep
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Reduce

/-!
# The surface of an action on a tree

An action of the fundamental group of a compact smooth 3-manifold on a tree gives a labelled
surface, a regular level of the initial function; simplified, it has no compressing disc, is
π₁-injective and has no component to delete, and it is not empty when the action fixes no vertex.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]
  {T : SimpleGraph V}

/-- The action on the oriented edges of a graph that it preserves. -/
def smulEdge (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (g : FundamentalGroup M x₀) (e : {e : V × V // T.Adj e.1 e.2}) :
    {e : V × V // T.Adj e.1 e.2} :=
  ⟨g • e.1, hadj g e.2⟩

/-- An action on a tree that preserves adjacency and inverts no edge gives a labelled surface. It
misses the boundary when the boundary has a labelling. -/
theorem exists_isLabelledSurface_of_action [CompactSpace M] [T2Space M] (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T) {W₀ : Set M}
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) W₀)
    (hW₀ : W₀ = ∅ ∨ W₀ = manifoldBoundary 3 M) :
    ∃ S : Set M, IsLabelledSurface (fun g (v : V) => g • v) (smulEdge hadj) S ∧
      S ∩ W₀ = ∅ := by
  obtain ⟨U, h, hU, hdisj, hh, hmaps, hcl, hlab⟩ := exists_initialLevel hT hadj hinv L₀
    (hW₀.imp_right fun e => e.trans (manifoldBoundary_eq_boundary (n := 3) (M := M)))
  have hK : IsCompact (U ∩ h ⁻¹' Icc (1 / 3) (2 / 3)) :=
    (hcl (Icc (1 / 3) (2 / 3)) isClosed_Icc (Icc_subset_Ioo (by norm_num) (by norm_num))).isCompact
  obtain ⟨c, hc, hS⟩ :=
    exists_isSmoothTwoSidedSurface_level hU hh (show (1 / 3 : ℝ) < 2 / 3 by norm_num) hK
  obtain ⟨⟨Lc⟩, L, hL⟩ := hlab c ⟨by linarith [hc.1], by linarith [hc.2]⟩
  refine ⟨_, ⟨hS, ⟨Lc⟩, ⟨{
      toFun := fun x hx p => ⟨L.toFun x hx p, hL x hx p⟩
      map_loop := fun x hx g p => Subtype.ext (L.map_loop x hx g p)
      map_path := fun x y hx hy p η hη => Subtype.ext (L.map_path x y hx hy p η hη) }⟩⟩, ?_⟩
  exact eq_empty_of_forall_notMem fun x hx => disjoint_left.1 hdisj hx.1.1 hx.2

/-- When every labelled surface without a property has a smaller one, an action on a tree without
fixed vertex gives a labelled surface with the property that is not empty and has no component to
delete; it misses a labelled boundary. -/
theorem exists_reduced_surface_of_action_of_step [CompactSpace M] [T2Space M] (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T) {W₀ : Set M}
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) W₀)
    (hW₀ : W₀ = ∅ ∨ W₀ = manifoldBoundary 3 M)
    (hfix : ∀ v : V, ∃ g : FundamentalGroup M x₀, g • v ≠ v) {P : Set M → Prop}
    (hstep : ∀ S : Set M, IsLabelledSurface (fun g (v : V) => g • v) (smulEdge hadj) S → ¬ P S →
      ∃ S', IsLabelledSurface (fun g (v : V) => g • v) (smulEdge hadj) S' ∧
        (S ∩ manifoldBoundary 3 M = ∅ → S' ∩ manifoldBoundary 3 M = ∅) ∧
        surfaceMeasure S' < surfaceMeasure S) :
    ∃ S : Set M, IsLabelledSurface (fun g (v : V) => g • v) (smulEdge hadj) S ∧
      S.Nonempty ∧ S ∩ W₀ = ∅ ∧ P S ∧
      ∀ x ∈ S,
        (Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ¬ BoundsBall (connectedComponentIn S x)) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S x) := by
  obtain ⟨S₀, h₀, hd⟩ := exists_isLabelledSurface_of_action hT hadj hinv L₀ hW₀
  obtain ⟨S, hS, hbd, hP, hred⟩ := h₀.exists_reduced_of_step hstep
  refine ⟨S, hS, hS.nonempty hfix, ?_, hP, hred⟩
  rcases hW₀ with rfl | rfl
  · exact inter_empty S
  · exact hbd hd

/-- An action on a tree without fixed vertex gives a labelled surface that is not empty, has no
compressing disc, is π₁-injective, and has no sphere component bounding a ball and no component
parallel to the boundary; it misses a labelled boundary. -/
theorem exists_reduced_surface_of_action [CompactSpace M] [T2Space M] (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T) {W₀ : Set M}
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) W₀)
    (hW₀ : W₀ = ∅ ∨ W₀ = manifoldBoundary 3 M)
    (hfix : ∀ v : V, ∃ g : FundamentalGroup M x₀, g • v ≠ v) :
    ∃ S : Set M, IsLabelledSurface (fun g (v : V) => g • v) (smulEdge hadj) S ∧
      S.Nonempty ∧ S ∩ W₀ = ∅ ∧ (¬ IsCompressibleSurface S ∧ IsPi1Injective S) ∧
      ∀ x ∈ S,
        (Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ¬ BoundsBall (connectedComponentIn S x)) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S x) :=
  exists_reduced_surface_of_action_of_step hT hadj hinv L₀ hW₀ hfix
    (P := fun T : Set M => ¬ IsCompressibleSurface T ∧ IsPi1Injective T)
    fun S h hP => (em (IsCompressibleSurface S)).elim h.exists_lt_of_isCompressible fun hc =>
      let ⟨S', hS', hb, hlt⟩ := h.exists_lt_of_not_isPi1Injective fun hinj => hP ⟨hc, hinj⟩
      ⟨S', hS', hb.trans, hlt⟩

end Canon
