/-
Disjoint atlases for a realisation of a trivalent graph.
-/
import Canon.Clasper.GraphRealisation
import Canon.Lemmas.Clasper.AtlasSqueeze
import Canon.Lemmas.Manifold3.YBracketExists

/-!
# The atlases of a realisation

A realisation of a trivalent graph by Y-graphs comes with untwisted atlases of star charts.
Composed with squeezes that fix the stars they keep the cores of the Hopf balls, and the regions
covered by different members are disjoint.

## Main definitions and results

* `Manifold3.KKT.RealisationAtlas`: the atlases with the data of the realisation, disjoint.
* `Manifold3.KKT.nonempty_realisationAtlas`: every realisation has them.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT

open Clasper

/-- The model space. -/
private abbrev Space₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
  {S : Fin m → GraphClasper o (∅ : Set M)}

/-- The data of a realisation with atlases that cover disjoint regions. -/
structure RealisationAtlas (D : Jacobi.Diagram (Fin m) Empty)
    (S : Fin m → GraphClasper o (∅ : Set M)) where
  /-- The incidences. -/
  ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
    Fin (S v).numEdges × Bool
  /-- The star charts. -/
  χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M
  /-- The node of each member. -/
  node : ∀ v, Fin (S v).numNodes
  /-- The leaves at the slots of the nodes. -/
  leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves
  /-- The balls of the edges. -/
  ball : Fin m × Fin 3 → Space₃ → M
  isYGraph : ∀ v, (S v).IsYGraph
  isAtlas : ∀ v, IsAtlas o ∅ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends v)
    (fun _ => false) (χ v)
  bijective_leafAt : ∀ v, Function.Bijective (leafAt v)
  slot : ∀ v i n, (ends v (Sum.inl (leafAt v i))).1 = (ends v (Sum.inr (Sum.inr (n, i)))).1
  disjoint_ball : Set.Pairwise (D.tailSlots : Set (Fin m × Fin 3))
    (fun h h' => Disjoint (range (ball h)) (range (ball h')))
  ball_cores : ∀ h ∈ D.tailSlots,
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ball h) ∧ Function.Injective (ball h) ∧
      (Manifold.Orientation.euclidean 3).Preserves o (ball h) ∧
      ∀ t : ℝ,
        χ h.1 (Sum.inl (leafAt h.1 h.2)) (0, Complex.exp (t * Complex.I)) =
          ball h (hopfCircle false 1 t) ∧
        χ (D.slotPair h).1 (Sum.inl (leafAt (D.slotPair h).1 (D.slotPair h).2))
            (0, Complex.exp (t * Complex.I)) =
          ball h (hopfCircle true 1 t)
  disjoint : Pairwise fun v w =>
    Disjoint (⋃ c, χ v c '' chartDomain c) (⋃ c, χ w c '' chartDomain c)

/-- The core circle of a leaf lies on the standard annulus. -/
theorem mem_stdAnnulus_core (t : ℝ) :
    ((0 : ℝ), Complex.exp (t * Complex.I)) ∈ stdAnnulus := by
  have h : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  refine ⟨⟨rfl, by rw [h]; norm_num, fun k => (Complex.re_le_norm _).trans ?_⟩,
    by rw [h]; norm_num⟩
  rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul, h]
  norm_num

/-- **The atlases of a realisation, squeezed apart**: their regions are disjoint. -/
theorem nonempty_realisationAtlas [T2Space M] (hS : IsGraphRealisation D S) :
    Nonempty (RealisationAtlas D S) := by
  obtain ⟨hY, hd, ends, χ, leafAt, φ, hat, hbij, hslot, hball, hφ⟩ := hS
  obtain ⟨O, hO, hKO, hOd⟩ :=
    GraphClasper.exists_disjoint_open_superset (fun v => (S v).isCompact_carrier) hd
  choose χ' hat' hsub heq using fun v => (hat v).exists_isAtlas_subset_eqOn (hO v) (hKO v)
  have hin : ∀ v, (⋃ c, χ' v c '' chartDomain c) ⊆ O v :=
    fun v => iUnion_subset fun c => (hsub v c).trans inter_subset_left
  have hfix : ∀ v l (t : ℝ), χ' v (Sum.inl l) (0, Complex.exp (t * Complex.I)) =
      χ v (Sum.inl l) (0, Complex.exp (t * Complex.I)) :=
    fun v _ t => heq v _ (Or.inl (mem_stdAnnulus_core t))
  refine ⟨{
    ends := ends
    χ := χ'
    node := fun v => ⟨0, by rw [(hY v).1]; exact one_pos⟩
    leafAt := leafAt
    ball := φ
    isYGraph := hY
    isAtlas := hat'
    bijective_leafAt := hbij
    slot := hslot
    disjoint_ball := hball
    ball_cores := fun h hh => ?_
    disjoint := fun v w hvw => (hOd hvw).mono (hin v) (hin w) }⟩
  obtain ⟨h1, h2, h3, -, -, -, -, h4⟩ := hφ h hh
  exact ⟨h1, h2, h3, fun t =>
    ⟨(hfix _ _ t).trans (h4 t).1, (hfix _ _ t).trans (h4 t).2.2.1⟩⟩

end Manifold3.KKT

end
