/-
The copies in a turn about a handle near the exchange of two copies of a manifold.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeRoom
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay

/-!
# A turn near the exchange

In a turn about a handle the field is carried to copies of itself. At the end of this nothing has
moved in the middle of the handles, where two copies of a manifold exchange their fields, and the
frame there is the one of the beginning.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.eventually_turn_eq`: nothing moves.
* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.rotation_eq_one`: **the frame does not turn.**
-/

open Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The points near the exchange are in the middle of the handles. -/
theorem exists_handle_of_mem_exchangeRoom {s : FineScale w d} {z : M}
    (hz : z ∈ N.exchangeRoom s) : ∃ k, ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3))
      (s.right + s.room), N.handle k p = z := by
  have h1 : z ∈ {y | N.roomCutoff s y = 1} := interior_subset hz
  obtain ⟨k, p, -, hp, rfl⟩ := N.exists_of_roomCutoff_ne_zero s (h1.trans_ne one_ne_zero)
  exact ⟨k, p, s.roomBox_subset (s.tsupport_roomPart_subset (subset_tsupport _ hp)), rfl⟩

/-- Handles are disjoint. -/
private theorem handle_notMem (hB : H.radius 0 ≤ B) {k j : Fin g ⊕ Fin g} (hkj : k ≠ j)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
    N.handle k p ∉ (N.handle j).target := fun h1 =>
  disjoint_left.1 (N.disjoint hkj) (.inl ((N.handle k).map_source
    ((N.isScaled k).source_eq ▸ ball_subset_ball hB hp))) (.inl h1)

/-- The middle of each handle is calm. -/
theorem image_ball_subset_calm (hB : H.radius 0 ≤ B) (y : SymmetricProductSpace S g)
    (x : Fin g ⊕ Fin g → ℝ) (j k : Fin g ⊕ Fin g) :
    N.handle k '' ball 0 (H.radius 0) ⊆ N.calm y x j := by
  rintro _ ⟨p, hp, rfl⟩
  obtain rfl | hk := eq_or_ne k j
  · exact .inl (.inr ⟨p, ball_subset_closedBall hp, rfl⟩)
  · exact .inr (handle_notMem hB hk hp)

variable {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}
  (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K') (hB : H.radius 0 ≤ B) (k : Fin g ⊕ Fin g)
  {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0))
include h hB hp

namespace IsTurnWay

/-- **Nothing moves** in the middle of the handles: after a full turn all points are back, and the
slide begins later. -/
theorem eventually_turn_eq : ∀ᶠ z in 𝓝 (N.handle k p), Θ 0 1 z = z ∧ Θ 1 1 z = z := by
  rw [← (N.handle k).map_nhds_eq ((N.isScaled k).source_eq ▸ ball_subset_ball hB hp),
    eventually_map]
  filter_upwards [isOpen_ball.mem_nhds hp] with q hq
  obtain rfl | hk := eq_or_ne k j
  · refine ⟨(h.isFullTurn.turn_handle 1 q hq).trans (congrArg (N.handle k) ?_),
      h.isFullTurn.slide_handle q hq⟩
    ext i
    fin_cases i <;> simp
  · have h1 := h.isFullTurn.eq_self _ (handle_notMem hB hk hq)
    exact ⟨h1.1 1, h1.2⟩

/-- Up to the copies the frame in the middle of the handles is the one of the beginning. -/
theorem frame_eq_of_le_three {u : ℝ} (hu : u ≤ 3) (l : Fin 3) :
    (K (u, 0)).frame l (N.handle k p) = G₁.frame l (N.handle k p) := by
  have h0 := h.isCopyWay
  have h1 : N.handle k p ∈ N.calm y (Function.update x j (x j + w)) j :=
    image_ball_subset_calm hB _ _ _ k ⟨p, hp, rfl⟩
  have h2 (v : ℝ) (hv : v ≤ 2) : (K (v, 0)).frame l (N.handle k p) = G₁.frame l (N.handle k p) := by
    rcases le_or_gt v 1 with h3 | h3
    · exact h0.eventually_frame_first.self_of_nhdsSet _ h1 v h3 l
    · rw [h0.frame_slide v ⟨h3.le, hv⟩]
      exact h0.eventually_frame_first.self_of_nhdsSet _ h1 1 le_rfl l
  rcases le_or_gt u 2 with h3 | h3
  · exact h2 u h3
  · exact (h0.eventually_frame_third.self_of_nhdsSet _
      ⟨_, h1, (h.eventually_turn_eq hB k hp).self_of_nhds.2⟩ u ⟨h3.le, hu⟩ l).trans (h2 2 le_rfl)

/-- **The last copy has the frame of the first one** in the middle of the handles. -/
theorem frame_three_eq (l : Fin 3) :
    (K (3, 0)).frame l (N.handle k p) = (K (4, 0)).frame l (N.handle k p) := by
  rw [h.frame_eq_of_le_three hB k hp le_rfl, h.isCopyWay.frame_slide' 4 le_rfl]

/-- **The frame does not turn** from the first copy to the last one, in the middle of the
handles. -/
theorem rotation_eq_one {Ψ : M → M} (hΨ : ∀ z, Ψ z = Θ 0 1 z) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ i, mfderiv (𝓡 3) (𝓡 3) Ψ (N.handle k p) (-(K (4, 0)).frame i (N.handle k p)) =
      ∑ l, R i l • -(K (3, 0)).frame l (Ψ (N.handle k p))) : R = 1 := by
  have h1 : Ψ =ᶠ[𝓝 (N.handle k p)] id :=
    (h.eventually_turn_eq hB k hp).mono fun z hz => (hΨ z).trans hz.1
  have h2 := h.isCopyWay.frame_slide' 4 le_rfl
  have h3 (z : M) (hz : z = N.handle k p) (i : Fin 3)
      (h4 : (-G₁.frame i (N.handle k p) : EuclideanSpace ℝ (Fin 3)) =
        ∑ l, R i l • -(K (3, 0)).frame l z) :
      G₁.frame i (N.handle k p) = ∑ l, R i l • G₁.frame l (N.handle k p) := by
    subst hz
    simp only [h.frame_eq_of_le_three hB k hp le_rfl, smul_neg, Finset.sum_neg_distrib] at h4
    exact neg_injective h4
  rw [← frameMatrix_eq_of_forall_eq_sum_smul G₁.isFrame fun i => h3 _ h1.self_of_nhds i ?_]
  · exact frameMatrix_eq_of_forall_eq_sum_smul G₁.isFrame fun i => by simp [Matrix.one_apply]
  · refine Eq.trans ?_ (hR i)
    rw [h1.mfderiv_eq, mfderiv_id, h2]
    rfl

end IsTurnWay

end SeibergWitten.HeegaardPlug.AlignedField
