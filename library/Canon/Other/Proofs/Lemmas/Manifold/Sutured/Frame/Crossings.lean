import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Components
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Count
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Position
import Canon.Other.Proofs.Lemmas.Topology.ComponentsPartition

/-!
# Crossings are conserved when a disc is cut

A sheet in position meets a disc of a frame in arcs with ends on the edge. A cut of small width
divides the disc into one piece more than there are arcs, and the new sutures cross it once near
each old crossing and once near each end of an arc. So the crossings less two of the pieces add up
to the crossings less two of the disc.

## Main results

* `Canon.Sutured.Frame.sum_pieces_index`
* `Canon.Sutured.Frame.IsTransversal.sum_pieces_index`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {O : Set N} {P : Piece N} (F : Frame O P) {φ : N → ℂ} {D : Set N}

/-- A cut of small width keeps the crossings less two of a disc, summed over its pieces. -/
theorem sum_pieces_index (hφ : P.IsSheet φ) (hD : D ∈ F.discs)
    (hcores : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1)
    (htr : ∀ x ∈ D, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (hedge : ∀ x ∈ D, P.height x = 0 → φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
    (hcorner : ∀ x ∈ D ∩ P.sutures, φ x ≠ 1)
    (harcs : ∀ x ∈ D ∩ φ ⁻¹' {1},
      (connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩ P.edge).Nonempty) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∑ᶠ E ∈ connectedComponentIn (D ∩ {y | 0 ≤ P.cutHeight φ δ y}) ''
          (D ∩ {y | 0 ≤ P.cutHeight φ δ y}),
        (((E ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard : ℤ) - 2) =
      ((D ∩ P.sutures).ncard : ℤ) - 2 := by
  have hT := finite_sutures_union_rim F hφ hD hcores hcorner hedge
  have hrim := ncard_inter_rim F hφ hD hcores htr hedge harcs (hT.subset subset_union_right)
  filter_upwards [eventually_ncard_crossings F hφ hD hcores hcorner hedge,
    eventually_ncard_pieces F hφ hD hcores htr hedge] with δ ⟨hS, hScard⟩ ⟨hP, hPcard⟩
  set C := D ∩ {y | 0 ≤ P.cutHeight φ δ y}
  set S := {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}
  have hSC : D ∩ S ⊆ C := fun y hy => ⟨hy.1, hy.2.1.ge⟩
  have hE : ∀ E ∈ connectedComponentIn C '' C, E ∩ S = E ∩ (D ∩ S) := by
    rintro _ ⟨y, -, rfl⟩
    rw [← inter_assoc, inter_eq_left.2 ((connectedComponentIn_subset _ _).trans inter_subset_left)]
  have hsum := finsum_ncard_connectedComponentIn_inter hP hS hSC
  rw [finsum_mem_eq_finite_toFinset_sum _ hP] at hsum ⊢
  rw [Finset.sum_congr rfl fun E hE' => by rw [hE E (hP.mem_toFinset.1 hE')],
    Finset.sum_sub_distrib, ← Nat.cast_sum, hsum, hScard, hrim, Finset.sum_const, nsmul_eq_mul,
    ← ncard_eq_toFinset_card _ hP, hPcard]
  push_cast
  ring

variable {F} in
omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Each component of a transversal sheet on a disc reaches the edge. -/
theorem IsTransversal.arcs_of_mem_discs (hF : F.IsTransversal φ) (hD : D ∈ F.discs) {x : N}
    (hx : x ∈ D ∩ φ ⁻¹' {1}) : (connectedComponentIn (D ∩ φ ⁻¹' {1}) x ∩ P.edge).Nonempty := by
  have hDs := F.subset_discSet hD
  refine (hF.arcs x (hDs hx.1) hx.2).mono (inter_subset_inter_left _ ?_)
  intro y hy
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (show x ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} from
      ⟨hDs hx.1, hx.2⟩)) ?_ hy
  refine fun w hw => ⟨?_, (connectedComponentIn_subset _ _ hw).2⟩
  rw [← F.eq_of_mem_discs hD hx.1]
  exact connectedComponentIn_mono x inter_subset_left hw

variable {F} in
/-- For a transversal sheet a cut of small width keeps the crossings less two of each disc. -/
theorem IsTransversal.sum_pieces_index (hF : F.IsTransversal φ) (hφ : P.IsSheet φ)
    (hD : D ∈ F.discs) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∑ᶠ E ∈ connectedComponentIn (D ∩ {y | 0 ≤ P.cutHeight φ δ y}) ''
          (D ∩ {y | 0 ≤ P.cutHeight φ δ y}),
        (((E ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard : ℤ) - 2) =
      ((D ∩ P.sutures).ncard : ℤ) - 2 :=
  have hDs := F.subset_discSet hD
  F.sum_pieces_index hφ hD hF.off_cores (fun x hx => hF.transverse x (hDs hx))
    (fun x hx => hF.transverse_edge x (hDs hx)) (fun x hx => hF.off_sutures x (hDs hx.1) hx.2)
    fun _ hx => hF.arcs_of_mem_discs hD hx

end Canon.Sutured.Frame

end
