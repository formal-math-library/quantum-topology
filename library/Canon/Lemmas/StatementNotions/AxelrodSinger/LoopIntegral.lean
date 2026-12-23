/-
The integral of every graph along a polar family with diagonal values.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.LoopSum
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourVariation
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.Pieces
import Canon.Lemmas.StatementNotions.AxelrodSinger.LoopForms

/-!
# The integrals of all graphs

At every value of the parameter of a polar family with diagonal values the form of any trivalent
graph, edges from a vertex to itself included, has exactly one integral over the configurations of
distinct points.

## Main results

* `StatementNotions.AxelrodSinger.IsLoopFamily.existsUnique_isGraphIntegral`.
-/

open MulOpposite Set MeasureTheory Module Manifold Jacobi Jacobi.PointClusters Jacobi.Diagram
open Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology
open Manifold3.KKT (pieceBox IsPieceSupported IsSmoothOnTuples)

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E} {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **Every graph has exactly one integral** at every value of the parameter of a polar family
with diagonal values. -/
theorem IsLoopFamily.existsUnique_isGraphIntegral (h : IsLoopFamily Θ B τ α Ω ρ)
    (hd : IsFamilyData o τ α)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B) {m : ℕ}
    [NeZero m] (D : Diagram (Fin m) Empty) (t : ℝ) :
    ∃! r, IsGraphIntegral I o D B (familySlice Ω t) r := by
  classical
  obtain ⟨b₀, hb₀⟩ := exists_bilinForm_orthonormal_basis hB.1 hB.2.1
  obtain ⟨q₀, hq₀⟩ := exists_fibre_choice (P := P)
  choose U s hs hrange using fun z : Fin m → M =>
    exists_isParallelSection_finite Θ (finite_range z) hq₀
  obtain ⟨N, f₀, z, ε, w, he, hz, hzU, hw1, hws, hwK⟩ :
      ∃ (N : ℕ) (f₀ : Fin N → E3 → M) (z : Fin N → Fin m → M) (ε : Fin N → ℝ)
        (w : Fin N → (Fin m → M) → ℝ),
        (∀ k, IsEndParametrisation o (f₀ k) ∧ IsRadius (f₀ k) 1 (z k) (ε k) ∧ ε k ≤ 1 / 2) ∧
        (∀ k v, z k v ≠ f₀ k 0) ∧
        (∀ k v, ∀ u ∈ Metric.closedBall (placeCentre (f₀ k) (z k v)) (ε k),
          placeMap (f₀ k) (z k v) u ∈ U (z k)) ∧
        (∀ x, ∑ k, w k x = 1) ∧ (∀ k, IsSmoothOnTuples (w k)) ∧
        ∀ k, IsPieceSupported (f₀ k) (z k) (ε k) (w k) := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0,
        fun k => k.elim0, fun x => isEmptyElim (x 0), fun k => k.elim0, fun k => k.elim0⟩
    exact exists_pieces_within o (fun z _ => U z)
      fun z v => (hs z).1.mem_nhds (hrange z ⟨v, rfl⟩)
  have hball := fun k => fun x (hx : x ∈ pieceBox (f₀ k) (z k) (ε k)) =>
    Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx
  have hiff := Manifold3.KKT.isIntegralOverConfigurations_densityOf_iff (o := o)
    (C := Fin m × Fin 3 → Fin (finrank ℝ E)) (Θ := graphParameterForm Ω D I B b₀ q₀)
    (slotPair_involutive D) (mem_tailSlots_iff D) (fun k => (he k).1) le_rfl (fun k => (he k).2.1)
    hw1 hws hwK
    (hdiam := fun k => norm_sub_le_one_of_pieceWeight (he k).1 (he k).2.1 (he k).2.2 (hwK k))
    (hB := fun k => isColouredReading_graphParameterForm (b := b₀) (D := D) hB.1.eq hB.2.2
      h.equivariant hb₀ hq₀ (he k).1 le_rfl (he k).2.1 fun x hx i =>
        ((hs (z k)).2.2 _ (hzU k i _ (hball k x hx i))).1)
    (hC1 := fun k c a _ t x hx hsep => (h.contDiffAt_pieceColourForms hd (hs (z k)) (he k).1 le_rfl
      (he k).2.1 (hzU k) (⇑b₀) D c hx hsep t a).of_le (by simp))
    (hbdd := fun k c => h.isTreeBounded_pieceColourForms hd (hs (z k)) (he k).1 le_rfl (he k).2.1
      (hzU k) (⇑b₀) D c (hz k) (isCompact_singleton (x := t)) fun x hx => hball k x
        ((Manifold3.KKT.tsupport_pieceWeight (he k).1 le_rfl (he k).2.1 (hwK k)).2 hx))
    (mem_singleton t)
  have hslice : Manifold3.KKT.densityOf (graphParameterForm Ω D I B b₀ q₀) t =
      fun x u => graphForm I D B b₀ (familySlice Ω t) q₀ x fun a i => slotVector i u a :=
    funext fun x => funext fun u => densityOf_graphParameterForm (D := D) (q := q₀) t x u
  rw [hslice] at hiff
  refine ⟨_, ⟨⟨b₀, hb₀⟩, fun b hb q hq => ?_⟩, fun r hr => (hiff r).1 (hr.2 b₀ hb₀ q₀ hq₀)⟩
  choose a ha using fun y : M => P.exists_smul_eq (p := q₀ y) (q := q y) ((hq₀ y).trans (hq y).symm)
  rw [graphForm_eq_of_orthonormal hB.1.eq hb hb₀, show q = fun y => op (a y) • q₀ y from
    funext fun y => (ha y).symm, graphForm_eq_of_fibre_change hB.1.eq hB.2.2
      (fun a a' p p' v ξ ζ => h.equivariant t a a' p p' (fun i => (0, v i)) ξ ζ) hb₀ a]
  exact (hiff _).2 rfl

end StatementNotions.AxelrodSinger

end
