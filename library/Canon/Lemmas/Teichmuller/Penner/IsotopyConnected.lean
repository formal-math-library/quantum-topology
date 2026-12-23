/-
Any two ideal triangulations of a punctured surface are joined, up to isotopy, by flips.
-/
import Canon.Lemmas.FareySet.FlipCover
import Canon.Lemmas.QuantumTrace.Bridge.Transport
import Canon.Lemmas.Teichmuller.Penner.Isotopy
import Canon.Lemmas.Teichmuller.Penner.IsotopyArcs

/-!
# Flips connect the ideal triangulations of a punctured surface

Lift the first triangulation to a Farey set.  The second one is, up to isotopy, a triangulation
on the same Farey set, to which a chain of diagonal exchanges leads; each of them is carried by
a diagonal exchange of triangulations of the surface, and two triangulations of the surface with
one lift are isotopic.

## Main results

* `Surface.IdealTriangulation.exists_reflTransGen_isDiagonalExchange`: Whitehead's theorem.
-/

open Filter Topology Set

namespace FareySet.IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*} {n : ℕ}

/-- A chain of diagonal exchanges on the Farey set is carried by a chain of diagonal exchanges
of triangulations of the surface. -/
theorem exists_reflTransGen_isDiagonalExchange {T U : IdealTriangulation G p cusp ι}
    (h : Relation.ReflTransGen (fun U U' => ∃ i, IsFlip U U' i) T U)
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π) :
    ∃ (U₀ : Surface.IdealTriangulation S (Fin n) ι) (π' : C × C × C → Fin n × Fin 3),
      IsCornerMap G U.label U₀.side π' ∧ HasFaceLifts p cusp U.label U₀ π' ∧
      Relation.ReflTransGen (fun A B => ∃ (f₁ f₂ : Fin n) (k₁ k₂ : Fin 3), f₁ ≠ f₂ ∧
        A.IsDiagonalExchange B f₁ k₁ f₂ k₂) T₀ U₀ := by
  induction h with
  | refl => exact ⟨T₀, π, hπ, hL, Relation.ReflTransGen.refl⟩
  | tail _ hflip ih =>
    obtain ⟨B, π', hπ', hL', hB⟩ := ih
    obtain ⟨i, hi⟩ := hflip
    obtain ⟨B', π'', f₁, f₂, k₁, k₂, hne, -, hex, c1, c2, c3, c4, c5⟩ :=
      hi.exists_corner_map_lift B π' hπ'.label_eq hπ'.rotate hπ'.surj hπ'.eq_iff hL'
    exact ⟨B', π'', ⟨c1, c2, c3, c4⟩, c5, hB.tail ⟨f₁, f₂, k₁, k₂, hne, hex⟩⟩

end FareySet.IdealTriangulation

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g k : ℕ}
  {F F' ι ι' : Type*}

/-- **Whitehead's theorem.**  From any ideal triangulation of a punctured surface diagonal
exchanges lead to one whose edges are isotopic to those of any other. -/
theorem Surface.IdealTriangulation.exists_reflTransGen_isDiagonalExchange
    (hS : IsPuncturedSurface j g k) (T₁ : IdealTriangulation S F ι)
    (T₂ : IdealTriangulation S F' ι') :
    ∃ (n : ℕ) (A B : IdealTriangulation S (Fin n) ι) (σ : ι ≃ ι'),
      (∀ i, A.edgeSet i = T₁.edgeSet i) ∧
      Relation.ReflTransGen (fun A B => ∃ (f₁ f₂ : Fin n) (k₁ k₂ : Fin 3), f₁ ≠ f₂ ∧
        A.IsDiagonalExchange B f₁ k₁ f₂ k₂) A B ∧
      ∀ i, ∃ h : S ≃ₜ S, h.IsotopicB (Homeomorph.refl S) ∧
        h '' B.edgeSet i = T₂.edgeSet (σ i) := by
  have := hS.isOfType.connectedSpace
  have := hS.isOfType.t2Space
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, T, n, A, π, -, hπ, hL, hA⟩ :=
    FareySet.IdealTriangulation.exists_isLiftOfSide_hasFaceLifts T₁
  obtain ⟨U, m, U₀, πU, σ, hπU, hLU, hiso⟩ := T.exists_isotopic_edgeSet hS T₂
  have := T.isFareyAction
  have := T.finite_index
  obtain ⟨α, hchain⟩ := T.exists_reflTransGen_isFlip U
  obtain ⟨B, πB, hπB, hLB, hB⟩ :=
    FareySet.IdealTriangulation.exists_reflTransGen_isDiagonalExchange hchain hπ hL
  obtain ⟨-, -, e, -, -, he, hedge, -⟩ :=
    FareySet.exists_homeomorph_faceMap_of_label_eq_map
      T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp
      (fun l a b c => T.exists_le_cusp l a c b) (U.reindex α).isLabelling hπB hπU hLB hLU α
      (fun s => by simp [FareySet.IdealTriangulation.reindex])
  refine ⟨n, A, B, α.trans σ, hA, hB, fun i => ?_⟩
  obtain ⟨h, hh, him⟩ := hiso (α i)
  refine ⟨e.trans h, (he.symm.trans_homeomorph hh), ?_⟩
  rw [Equiv.trans_apply, ← him, ← hedge]
  exact Set.image_image h e _ |>.symm
