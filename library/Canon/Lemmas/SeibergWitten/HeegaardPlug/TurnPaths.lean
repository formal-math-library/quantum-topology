/-
The frames of the copies in a turn about a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RoomTurns

/-!
# The rotations of the copies in a turn

In a turn about a handle an isotopy carries a field to copies of itself, and their frames are
rotated against the ones that are carried along. In the handles these rotations are the same for all
turns, and off the handle of the turn nothing is rotated.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.rotation_eq_one_of_ne`: **other handles.**
* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.rotation_eq_rotation`: **two turns.**
-/

open Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold
open private rotation_eq from Canon.Lemmas.MonopoleFloer.Copies.PhasedFamilies
open private AlignedField.copyTurn_handle axisTurn norm_axisTurn from
  Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedHandles
open private AlignedField.frameMatrix_eq_of_isCopy from
  Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange
open private AlignedField.handle_notMem from Canon.Lemmas.SeibergWitten.HeegaardPlug.RoomTurns

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {ι : S → Y} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  (hμ : μ ≠ 0) (hB : H.radius 0 ≤ B)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Frames that are identified are so with the other sign. -/
private theorem isFrameIdentification_neg {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {E : OpenPartialHomeomorph Y Y} (h : IsFrameIdentification e e' E) :
    IsFrameIdentification (fun k y => -e k y) (fun k y => -e' k y) E :=
  ⟨h.contMDiffOn, h.contMDiffOn_symm, fun y hy k =>
    (map_neg _ _).trans (congrArg Neg.neg (h.mfderiv_eq y hy k))⟩

variable {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {K K' : ℝ × ℝ → ExactField o}
  (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K') (hG : G₁.frame = N.frame)
include hμ hB h hG

namespace IsTurnWay

/-- In the other handles the frame is that of the handle. -/
theorem frame_eq_of_ne {k : Fin g ⊕ Fin g} (hk : k ≠ j) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 (H.radius 0)) (u : ℝ) (l : Fin 3) :
    (K (u, 0)).frame l (N.handle k p) = N.frame l (N.handle k p) := by
  have h0 := h.isCopyWay
  have h4 : (K (4, 0)).frame = N.frame := (h0.frame_slide' 4 le_rfl).trans hG
  rcases le_or_gt u 3 with hu | hu
  · rw [h.frame_eq_of_le_three hB k hp hu, hG]
  rcases le_or_gt 4 u with hu' | hu'
  · rw [h0.frame_slide' u hu', hG]
  have h1 (v : ℝ) : ∀ᶠ q in 𝓝 p, Θ 0 v (N.handle k q) = N.handle k (id q) :=
    (isOpen_ball.eventually_mem hp).mono fun q hq =>
      (h.isFullTurn.eq_self _ (AlignedField.handle_notMem hB hk hq)).1 v
  have h2 (v : ℝ) (z : Y) : (frameMatrix N.isFrame (K (v, 0)).frame z).PosDef := by
    have h3 {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (he : G₁.frame = e)
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
        frameMatrix G₁.isFrame (K (v, 0)).frame z = frameMatrix he' (K (v, 0)).frame z := by
      subst he
      rfl
    exact h3 hG N.isFrame ▸ h0.posDef (v, 0) z
  have h3 := AlignedField.frameMatrix_eq_of_isCopy N hμ (h0.isCopy u ⟨hu.le, hu'.le⟩)
    (h0.isCopy 4 ⟨by norm_num, le_rfl⟩) h4 h4 (h2 u) (h2 4) mdifferentiable_id.mdifferentiableAt
    (ball_subset_ball hB hp) (ball_subset_ball hB hp) (h1 _) (h1 _)
  have h5 (v : ℝ) := sum_frameMatrix_smul N.isFrame (K (v, 0)).frame l (N.handle k p)
  simp only [id_eq] at h3
  rw [← h5 u, h3, h5 4, h4]

/-- **Nothing is rotated** in the other handles. -/
theorem rotation_eq_one_of_ne {ψ : ℝ → ℝ} {v : ℝ} {k : Fin g ⊕ Fin g} (hk : k ≠ j)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ i, mfderiv (𝓡 3) (𝓡 3) (copyTurn (Θ 0) ψ v).symm (N.handle k p)
      (-(K (3 + ψ v, 0)).frame i (N.handle k p)) =
        ∑ l, R i l • -(K (3 + ψ 0, 0)).frame l ((copyTurn (Θ 0) ψ v).symm (N.handle k p))) :
    R = 1 := by
  have h0 (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ ball 0 (H.radius 0)) :
      (copyTurn (Θ 0) ψ v).symm (N.handle k q) = N.handle k q := by
    have h1 := (h.isFullTurn.eq_self _ (AlignedField.handle_notMem hB hk hq)).1
    refine (copyTurn (Θ 0) ψ v).injective (((copyTurn (Θ 0) ψ v).apply_symm_apply _).trans ?_)
    have h2 : (Θ 0 1).symm (N.handle k q) = N.handle k q :=
      (Θ 0 1).injective (((Θ 0 1).apply_symm_apply _).trans (h1 1).symm)
    exact ((congrArg (Θ 0 (1 - ψ v)) h2).trans (h1 _)).symm
  have h1 : (copyTurn (Θ 0) ψ v).symm =ᶠ[𝓝 (N.handle k p)] id := by
    refine Filter.Eventually.filter_mono ((N.handle k).map_nhds_eq
      ((N.isScaled k).source_eq ▸ ball_subset_ball hB hp)).ge (eventually_map.2 ?_)
    exact (isOpen_ball.eventually_mem hp).mono h0
  have h2 (z : Y) (hz : z = N.handle k p) (i : Fin 3)
      (h3 : (-N.frame i (N.handle k p) : EuclideanSpace ℝ (Fin 3)) =
        ∑ l, R i l • -(K (3 + ψ 0, 0)).frame l z) :
      N.frame i (N.handle k p) = ∑ l, R i l • N.frame l (N.handle k p) := by
    subst hz
    simp only [h.frame_eq_of_ne hμ hB hG hk hp, smul_neg, Finset.sum_neg_distrib] at h3
    exact neg_injective h3
  rw [← frameMatrix_eq_of_forall_eq_sum_smul N.isFrame fun i => h2 _ h1.self_of_nhds i ?_]
  · exact frameMatrix_eq_of_forall_eq_sum_smul N.isFrame fun i => by simp [Matrix.one_apply]
  · refine Eq.trans ?_ (hR i)
    rw [h1.mfderiv_eq, mfderiv_id, h.frame_eq_of_ne hμ hB hG hk hp]
    rfl

/-- **Two turns** rotate the frames in the same way, in the two handles which are turned. -/
theorem rotation_eq_rotation {y' : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ}
    {j' : Fin g ⊕ Fin g} {ζ' : ℝ} {G' G₀' G₁' : ExactField o} {Θ' : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {K₁ K₁' : ℝ × ℝ → ExactField o} (h' : N.IsTurnWay y' x' j' ζ' G' G₀' G₁' Θ' K₁ K₁')
    (hG' : G₁'.frame = N.frame) {ψ ψ' : ℝ → ℝ} {v v' : ℝ} (h0 : ψ 0 = ψ' 0) (hv : ψ v = ψ' v')
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) {z z' : Y}
    (hz : z = copyTurn (Θ 0) ψ v (N.handle j p)) (hz' : z' = copyTurn (Θ' 0) ψ' v' (N.handle j' p))
    {R R' : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ i, mfderiv (𝓡 3) (𝓡 3) (copyTurn (Θ 0) ψ v).symm z (-(K (3 + ψ v, 0)).frame i z) =
      ∑ l, R i l • -(K (3 + ψ 0, 0)).frame l ((copyTurn (Θ 0) ψ v).symm z))
    (hR' : ∀ i, mfderiv (𝓡 3) (𝓡 3) (copyTurn (Θ' 0) ψ' v').symm z'
      (-(K₁ (3 + ψ' v', 0)).frame i z') =
        ∑ l, R' i l • -(K₁ (3 + ψ' 0, 0)).frame l ((copyTurn (Θ' 0) ψ' v').symm z')) : R = R' := by
  obtain ⟨r, hr⟩ : ∃ r, r = H.radius 0 := ⟨_, rfl⟩
  have h1 (u : ℝ) : IsFrameIdentification (fun l y => -(K (u, 0)).frame l y)
      (fun l y => -(K₁ (u, 0)).frame l y) (N.exchange j j' r) := by
    refine isFrameIdentification_neg (N.isFrameIdentification_exchange hμ fun p hp => ?_)
    have hL (z w k) := image_ball_subset_calm (N := N) hB z w k
    have h2 := h.isCopyWay.frameMatrix_swap N hμ hB h'.isCopyWay hG hG'
      (fun k => subset_inter (hL _ _ _ k) (hL _ _ _ k)) h.isFullTurn h'.isFullTurn u j (hr ▸ hp)
    rwa [Equiv.swap_apply_left] at h2
  -- the points that are turned
  have h2 (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ ball 0 r) : ∃ q' ∈ ball 0 r,
      copyTurn (Θ 0) ψ v (N.handle j q) = N.handle j q' ∧
        copyTurn (Θ' 0) ψ' v' (N.handle j' q) = N.handle j' q' := by
    refine ⟨axisTurn (2 * Real.pi * Real.smoothTransition (ψ v)) q, ?_, ?_, ?_⟩
    · rwa [mem_ball_zero_iff, norm_axisTurn, ← mem_ball_zero_iff]
    · simpa using AlignedField.copyTurn_handle hB h.isFullTurn ψ v j (hr ▸ hq)
    · simpa [hv] using AlignedField.copyTurn_handle hB h'.isFullTurn ψ' v' j' (hr ▸ hq)
  have hs {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ ball 0 r) :
      N.handle j q ∈ (N.exchange j j' r).source ∧
        N.exchange j j' r (N.handle j q) = N.handle j' q :=
    have hq' := ball_subset_ball (hr.trans_le hB) hq
    ⟨N.mem_source_exchange.2 ⟨q, hq', hq, rfl⟩, N.exchange_handle r hq'⟩
  obtain ⟨q, hq, h3, h4⟩ := h2 p (hr ▸ hp)
  have h5 := (copyTurn (Θ 0) ψ v).symm_apply_apply (N.handle j p)
  have h6 : (copyTurn (Θ 0) ψ v).symm (N.handle j q) ∈ (N.exchange j j' r).source := by
    rw [← h3, h5]
    exact (hs (hr ▸ hp)).1
  rw [h3] at hz
  rw [h4, ← (hs hq).2, ← hz] at hz'
  subst hz'
  rw [← hz] at h6
  refine (rotation_eq (h1 (3 + ψ 0)) (h1 (3 + ψ v))
    (FurtherProofs.PropertyP.isLocalFrameOn_neg_fun (K₁ _).isFrame) (hz ▸ (hs hq).1) h6 ?_ hR
      (by rw [h0, hv]; exact hR')).symm
  filter_upwards [(copyTurn (Θ 0) ψ v).symm.continuous.continuousAt.eventually
    ((N.exchange j j' r).open_source.mem_nhds h6)] with z₁ hz₁
  obtain ⟨q₁, -, hq₁, h7⟩ := N.mem_source_exchange.1 hz₁
  obtain ⟨q₂, hq₂, h8, h9⟩ := h2 q₁ hq₁
  rw [← h7, (hs hq₁).2, ← (copyTurn (Θ 0) ψ v).apply_symm_apply z₁, ← h7, h8, (hs hq₂).2, ← h9]
  exact (copyTurn (Θ' 0) ψ' v').symm_apply_apply _

end IsTurnWay

end SeibergWitten.HeegaardPlug.AlignedField
