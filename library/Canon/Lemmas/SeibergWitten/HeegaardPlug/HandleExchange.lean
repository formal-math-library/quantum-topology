/-
Exchanges of the handles of aligned fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyWay

/-!
# Exchanges of handles

Near their zeros the handles of an aligned field are equal. If the same turn happens in two handles,
then the metrics of the copies are equal there, too, so that the coordinates carry one to the other.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.exchange`: the coordinates of two handles.
* `SeibergWitten.HeegaardPlug.AlignedField.IsFullTurn`: a turn of a handle about its axis.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.isFrameIdentification_exchange`
* `SeibergWitten.HeegaardPlug.IsCopyWay.frameMatrix_swap`: **ways that turn two handles** agree in
  all handles, if these two are exchanged.
-/

open Filter HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The metric of a copy** of `G` in the frame `e` of `G`, if the diffeomorphism has the matrix
`B` in this frame. -/
private theorem ExactField.IsCopy.transpose_mul_frameMatrix
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {G K : ExactField o}
    {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : G.IsCopy K Φ) (hG : G.frame = e) {x : M}
    {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : ∀ k, mfderiv (𝓡 3) (𝓡 3) Φ x (e k x) = ∑ j, B k j • e j (Φ x)) :
    (frameMatrix he K.frame (Φ x))ᵀ * frameMatrix he K.frame (Φ x) = Bᵀ * B := by
  subst hG
  let f (k : Fin 3) (y : M) : TangentSpace (𝓡 3) y := ∑ j, B k j • G.frame j y
  have hf : frameMatrix he f (Φ x) = B := frameMatrix_eq_of_forall_eq_sum_smul he fun _ => rfl
  have h1 : HasSameLengths f K.frame (Φ x) := fun a b hab => h.dotProduct_eq x a b <| by
    refine Eq.trans ?_ hab
    refine (map_sum (mfderiv (𝓡 3) (𝓡 3) Φ x) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    exact (map_smul (mfderiv (𝓡 3) (𝓡 3) Φ x) _ _).trans (congrArg (a k • ·) (hB k))
  have h2 : B.det ≠ 0 := fun h2 => by
    obtain ⟨a, ha, h3⟩ := exists_vecMul_eq_zero_iff.2 h2
    have h4 := h1 a 0 <| by
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      rw [sum_smul_eq he, hf, mulVec_transpose, h3]
      simp
    exact ha (dotProduct_self_eq_zero.1 (h4.trans (by simp)))
  have h3 := (HeegaardPlug.hasSameLengths_iff he (by rwa [hf])
    (isUnit_det_frameMatrix he K.isFrame _).ne_zero).1 h1
  rw [← h3, hf]

variable [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **A diffeomorphism in the coordinates of a handle** has the matrix that it has on `ℝ³`, in the
frame of the handle. -/
private theorem AlignedField.mfderiv_frame_of_eventuallyEq (N : AlignedField F A H P ν ε δ μ B)
    (hμ : μ ≠ 0)
    {j : Fin g ⊕ Fin g} {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)}
    (hρ : MDifferentiableAt (𝓡 3) (𝓡 3) ρ p) (hp : p ∈ ball 0 B) (hρp : ρ p ∈ ball 0 B)
    (hΦ : ∀ᶠ q in 𝓝 p, Φ (N.handle j q) = N.handle j (ρ q)) (k : Fin 3) :
    mfderiv (𝓡 3) (𝓡 3) Φ (N.handle j p) (N.frame k (N.handle j p)) =
      ∑ i, H.isFrame.coeff i (ρ p) (mfderiv (𝓡 3) (𝓡 3) ρ p (H.frame k p)) •
        N.frame i (Φ (N.handle j p)) := by
  have hf {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ ball 0 B) :
      MDifferentiableAt (𝓡 3) (𝓡 3) (N.handle j) q :=
    ((N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt ((N.handle j).open_source.mem_nhds
      ((N.isScaled j).source_eq ▸ hq))).mdifferentiableAt (by simp)
  have h1 {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ ball 0 B) (i : Fin 3) :
      N.frame i (N.handle j q) = μ⁻¹ • mfderiv (𝓡 3) (𝓡 3) (N.handle j) q (H.frame i q) := by
    rw [(N.isScaled j).mfderiv_frame q hq i, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have h2 := Filter.EventuallyEq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
    (show Φ ∘ N.handle j =ᶠ[𝓝 p] N.handle j ∘ ρ from hΦ)
  rw [mfderiv_comp p (Φ.contMDiff.mdifferentiable (by simp) _) (hf hp),
    mfderiv_comp p (hf hρp) hρ] at h2
  have h3 := (H.isFrame.coeff_sum_eq (fun q => mfderiv (𝓡 3) (𝓡 3) ρ p (H.frame k p))
    (mem_univ (ρ p))).symm
  have h4 : Φ (N.handle j p) = N.handle j (ρ p) := hΦ.self_of_nhds
  rw [h1 hp k, h4]
  refine (map_smul (mfderiv (𝓡 3) (𝓡 3) Φ (N.handle j p)) _ _).trans ?_
  refine (congrArg (μ⁻¹ • ·) (DFunLike.congr_fun h2 (H.frame k p))).trans ?_
  change μ⁻¹ • mfderiv (𝓡 3) (𝓡 3) (N.handle j) (ρ p) (mfderiv (𝓡 3) (𝓡 3) ρ p (H.frame k p)) = _
  conv_lhs => rw [← h3]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_comm, ← h1 hρp i]

/-- **Copies of fields in two handles.**  If two diffeomorphisms are the same map `ρ` in the
coordinates of the handles `i` and `h`, then the positive frames of the copies are the same
combinations of the frame of the handles. -/
private theorem AlignedField.frameMatrix_eq_of_isCopy (N : AlignedField F A H P ν ε δ μ B)
    (hμ : μ ≠ 0)
    {G G' K K' : ExactField o} {Φ Φ' : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hK : G.IsCopy K Φ)
    (hK' : G'.IsCopy K' Φ') (hG : G.frame = N.frame) (hG' : G'.frame = N.frame)
    (hP : ∀ x, (frameMatrix N.isFrame K.frame x).PosDef)
    (hP' : ∀ x, (frameMatrix N.isFrame K'.frame x).PosDef) {i h : Fin g ⊕ Fin g}
    {ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)}
    (hρ : MDifferentiableAt (𝓡 3) (𝓡 3) ρ p) (hp : p ∈ ball 0 B) (hρp : ρ p ∈ ball 0 B)
    (hΦ : ∀ᶠ q in 𝓝 p, Φ (N.handle i q) = N.handle i (ρ q))
    (hΦ' : ∀ᶠ q in 𝓝 p, Φ' (N.handle h q) = N.handle h (ρ q)) :
    frameMatrix N.isFrame K.frame (N.handle i (ρ p)) =
      frameMatrix N.isFrame K'.frame (N.handle h (ρ p)) := by
  have h1 := hK.transpose_mul_frameMatrix N.isFrame hG
    (N.mfderiv_frame_of_eventuallyEq hμ hρ hp hρp hΦ)
  have h2 := hK'.transpose_mul_frameMatrix N.isFrame hG'
    (N.mfderiv_frame_of_eventuallyEq hμ hρ hp hρp hΦ')
  rw [hΦ.self_of_nhds] at h1
  rw [hΦ'.self_of_nhds] at h2
  refine eq_of_mul_self_eq (hP _) (hP' _) ?_
  have h3 (x) : (frameMatrix N.isFrame K.frame x)ᵀ = frameMatrix N.isFrame K.frame x := by
    simpa using (hP x).isHermitian.eq
  have h4 (x) : (frameMatrix N.isFrame K'.frame x)ᵀ = frameMatrix N.isFrame K'.frame x := by
    simpa using (hP' x).isHermitian.eq
  rw [h3] at h1
  rw [h4] at h2
  exact h1.trans h2.symm

/-- In the ball of radius `H.radius 0` the isotopy `Φ` turns the handle `j` about its axis, up to a
full turn, and `Θ` does not move this ball. Both rest off the handle. The diffeomorphism `Φ 1` turns
the neck of the handle once on the way to its end, and moves nothing near the zero of the handle. -/
structure AlignedField.IsFullTurn (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    (Φ Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop where
  turn_handle (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 (H.radius 0)) :
    let α := 2 * π * Real.smoothTransition (1 - s)
    Φ s (N.handle j p) = N.handle j !₂[Real.cos α * p 0 - Real.sin α * p 1,
      Real.sin α * p 0 + Real.cos α * p 1, p 2]
  turn_neck : ∃ κ > 0, ∀ (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| ≤ κ →
    Φ 1 (N.neck j (z, t)) = N.neck j (z + (w * neckStep d t : ℝ), t)
  exists_isCompact : ∃ C ⊆ ball 0 B, IsCompact C ∧ (∀ p ∈ C,
    √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (d - 1) ∧ (p 2 = 0 → H.radius 1 ≤ ‖p‖)) ∧
      ∀ y ∉ N.handle j '' C, Φ 1 y = y
  slide_handle (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 (H.radius 0)) :
    Θ 1 (N.handle j p) = N.handle j p
  eq_self (x : M) (hx : x ∉ (N.handle j).target) : (∀ s, Φ s x = x) ∧ Θ 1 x = x

/-- **Two ways through copies agree in the handles**: if nothing but a turn happens in the ball of
radius `r` of the handles `i` and `h`, and it is the same turn, then the frames are the same
combinations of the frame of the handles. -/
private theorem IsCopyWay.frameMatrix_eq (N : AlignedField F A H P ν ε δ μ B) (hμ : μ ≠ 0)
    {G G' : ExactField o} {L' L'' : Set M} {Φ Θ Θ₁ Φ' Θ' Θ₁' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {K K' : ℝ × ℝ → ExactField o} (hK : IsCopyWay G L' Φ Θ Θ₁ K)
    (hK' : IsCopyWay G' L'' Φ' Θ' Θ₁' K') (hG : G.frame = N.frame) (hG' : G'.frame = N.frame)
    {i h : Fin g ⊕ Fin g} {r : ℝ} (hr : r ≤ B)
    (hL : N.handle i '' ball 0 r ⊆ L') (hL' : N.handle h '' ball 0 r ⊆ L'')
    {ρ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hρ : ∀ s, MDifferentiable (𝓡 3) (𝓡 3) (ρ s)) (hρr : ∀ s, ball 0 r ⊆ ρ s '' ball 0 r)
    (hΘ : ∀ p ∈ ball 0 r, Θ 1 (N.handle i p) = N.handle i p ∧ Θ' 1 (N.handle h p) = N.handle h p)
    (hΦ : ∀ s, ∀ p ∈ ball 0 r, Φ s (N.handle i p) = N.handle i (ρ s p) ∧
      Φ' s (N.handle h p) = N.handle h (ρ s p))
    (u : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 r) :
    frameMatrix N.isFrame (K (u, 0)).frame (N.handle i p) =
      frameMatrix N.isFrame (K' (u, 0)).frame (N.handle h p) := by
  have h1 {K₁ : ExactField o} {x : M} (hx : ∀ k, K₁.frame k x = N.frame k x) :
      frameMatrix N.isFrame K₁.frame x = 1 :=
    frameMatrix_eq_of_forall_eq_sum_smul N.isFrame fun k => by simp [hx, Matrix.one_apply]
  -- before the copies the frame is that of the handles
  have h2 {G₁ : ExactField o} {L₁ : Set M} {Φ₁ Ψ Ψ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
      {K₁ : ℝ × ℝ → ExactField o}
      (hK₁ : IsCopyWay G₁ L₁ Φ₁ Ψ Ψ' K₁) (hG₁ : G₁.frame = N.frame) {x : M} (hx : x ∈ L₁)
      (hΨ : Ψ 1 x = x) (hu : u ≤ 3) : frameMatrix N.isFrame (K₁ (u, 0)).frame x = 1 := by
    have h3 (v : ℝ) (hv : v ≤ 2) (k : Fin 3) : (K₁ (v, 0)).frame k x = N.frame k x := by
      rw [← hG₁]
      rcases le_or_gt v 1 with h4 | h4
      · exact hK₁.eventually_frame_first.self_of_nhdsSet x hx v h4 k
      · rw [hK₁.frame_slide v ⟨h4.le, hv⟩]
        exact hK₁.eventually_frame_first.self_of_nhdsSet x hx 1 le_rfl k
    rcases le_or_gt u 2 with h4 | h4
    · exact h1 (h3 u h4)
    · exact h1 fun k => (hK₁.eventually_frame_third.self_of_nhdsSet x ⟨x, hx, hΨ⟩ u
        ⟨h4.le, hu⟩ k).trans (h3 2 le_rfl k)
  have h3 {G₁ : ExactField o} {L₁ : Set M} {Φ₁ Ψ Ψ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
      {K₁ : ℝ × ℝ → ExactField o}
      (hK₁ : IsCopyWay G₁ L₁ Φ₁ Ψ Ψ' K₁) (hG₁ : G₁.frame = N.frame) (x : M) :
      (frameMatrix N.isFrame (K₁ (u, 0)).frame x).PosDef := by
    have h4 {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : G₁.frame = e)
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
        frameMatrix G₁.isFrame (K₁ (u, 0)).frame x = frameMatrix he' (K₁ (u, 0)).frame x := by
      subst he
      rfl
    exact h4 hG₁ N.isFrame ▸ hK₁.posDef (u, 0) x
  rcases le_or_gt u 3 with hu | hu
  · rw [h2 hK hG (hL ⟨p, hp, rfl⟩) (hΘ p hp).1 hu, h2 hK' hG' (hL' ⟨p, hp, rfl⟩) (hΘ p hp).2 hu]
  rcases le_or_gt 4 u with hu' | hu'
  · rw [h1 fun k => by rw [hK.frame_slide' u hu', hG],
      h1 fun k => by rw [hK'.frame_slide' u hu', hG']]
  · obtain ⟨p, hq, rfl⟩ := hρr (4 - u) hp
    have hq' : ∀ᶠ q in 𝓝 p, q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r := isOpen_ball.mem_nhds hq
    exact N.frameMatrix_eq_of_isCopy hμ (hK.isCopy u ⟨hu.le, hu'.le⟩)
      (hK'.isCopy u ⟨hu.le, hu'.le⟩) ((hK.frame_slide' 4 le_rfl).trans hG)
      ((hK'.frame_slide' 4 le_rfl).trans hG') (h3 hK hG) (h3 hK' hG') (hρ _ _)
      (ball_subset_ball hr hq) (ball_subset_ball hr hp)
      (hq'.mono fun q hq => (hΦ _ q hq).1) (hq'.mono fun q hq => (hΦ _ q hq).2)

/-- The turn about the third axis. -/
private def axisTurn (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos α * p 0 - Real.sin α * p 1, Real.sin α * p 0 + Real.cos α * p 1, p 2]

private theorem mdifferentiable_axisTurn (α : ℝ) : MDifferentiable (𝓡 3) (𝓡 3) (axisTurn α) := by
  refine mdifferentiable_iff_differentiable.2 (differentiable_euclidean.2 fun k => ?_)
  fin_cases k <;> simp [axisTurn] <;> fun_prop

private theorem ball_subset_image_axisTurn (α r : ℝ) : ball 0 r ⊆ axisTurn α '' ball 0 r := by
  refine fun p hp => ⟨axisTurn (-α) p, ?_, ?_⟩
  · have h1 : ‖axisTurn (-α) p‖ ^ 2 = ‖p‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      simp [axisTurn]
      linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq α
    rw [mem_ball_zero_iff] at hp ⊢
    rwa [← (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1] at hp
  · ext k
    fin_cases k
    · simp [axisTurn]
      linear_combination p 0 * Real.cos_sq_add_sin_sq α
    · simp [axisTurn]
      linear_combination p 1 * Real.cos_sq_add_sin_sq α
    · simp [axisTurn]

/-- **Ways that turn two handles** agree in all handles, if these two handles are exchanged. -/
theorem IsCopyWay.frameMatrix_swap (N : AlignedField F A H P ν ε δ μ B) (hμ : μ ≠ 0)
    (hB : H.radius 0 ≤ B) {G G' : ExactField o} {L' L'' : Set M}
    {Φ Θ Θ₁ Φ' Θ' Θ₁' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}
    (hK : IsCopyWay G L' Φ Θ Θ₁ K) (hK' : IsCopyWay G' L'' Φ' Θ' Θ₁' K') (hG : G.frame = N.frame)
    (hG' : G'.frame = N.frame) (hL : ∀ k, N.handle k '' ball 0 (H.radius 0) ⊆ L' ∩ L'')
    {i h : Fin g ⊕ Fin g} (hT : N.IsFullTurn i Φ Θ) (hT' : N.IsFullTurn h Φ' Θ') (u : ℝ)
    (k : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
    frameMatrix N.isFrame (K (u, 0)).frame (N.handle k p) =
      frameMatrix N.isFrame (K' (u, 0)).frame (N.handle (Equiv.swap i h k) p) := by
  have h0 {k j : Fin g ⊕ Fin g} (hkj : k ≠ j) {p : EuclideanSpace ℝ (Fin 3)}
      (hp : p ∈ ball 0 (H.radius 0)) : N.handle k p ∉ (N.handle j).target := fun h1 =>
    disjoint_left.1 (N.disjoint hkj) (.inl ((N.handle k).map_source
      ((N.isScaled k).source_eq ▸ ball_subset_ball hB hp))) (.inl h1)
  have h1 (k) := (hL k).trans inter_subset_left
  have h2 (k) := (hL k).trans inter_subset_right
  obtain rfl | hk := eq_or_ne k i
  · rw [Equiv.swap_apply_left]
    exact hK.frameMatrix_eq N hμ hK' hG hG' hB (h1 _) (h2 _) (ρ := fun s =>
      axisTurn (2 * π * Real.smoothTransition (1 - s))) (fun s => mdifferentiable_axisTurn _)
      (fun s => ball_subset_image_axisTurn _ _)
      (fun p hp => ⟨hT.slide_handle p hp, hT'.slide_handle p hp⟩)
      (fun s p hp => ⟨hT.turn_handle s p hp, hT'.turn_handle s p hp⟩) u hp
  · have hk' : Equiv.swap i h k ≠ h := fun h3 => hk <| by
      rw [Equiv.swap_apply_eq_iff.1 h3, Equiv.swap_apply_right]
    exact hK.frameMatrix_eq N hμ hK' hG hG' hB (h1 _) (h2 _) (ρ := fun _ => id)
      (fun _ => mdifferentiable_id) (fun _ => by simp)
      (fun p hp => ⟨(hT.eq_self _ (h0 hk hp)).2, (hT'.eq_self _ (h0 hk' hp)).2⟩)
      (fun s p hp => ⟨(hT.eq_self _ (h0 hk hp)).1 s, (hT'.eq_self _ (h0 hk' hp)).1 s⟩) u hp

namespace AlignedField

variable (N : AlignedField F A H P ν ε δ μ B)

/-- The points of the ball of radius `r` in the handle `i` go to the points with the same
coordinates in the handle `h`. -/
def exchange (i h : Fin g ⊕ Fin g) (r : ℝ) : OpenPartialHomeomorph M M :=
  ((N.handle i).restrOpen (ball 0 r) isOpen_ball).symm.trans (N.handle h)

theorem mem_source_exchange {i h : Fin g ⊕ Fin g} {r : ℝ} {x : M} :
    x ∈ (N.exchange i h r).source ↔ ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, p ∈ ball 0 r ∧
      N.handle i p = x := by
  have h0 (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  have h1 : (N.exchange i h r).source = {x | x ∈ (N.handle i).target ∧
      (N.handle i).symm x ∈ ball 0 r ∧ (N.handle i).symm x ∈ ball 0 B} := by
    ext x
    simp only [exchange, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, h0]
    simp
    tauto
  rw [h1]
  refine ⟨fun hx => ⟨_, hx.2.2, hx.2.1, (N.handle i).right_inv hx.1⟩, ?_⟩
  rintro ⟨p, hp, hr, rfl⟩
  have h2 : p ∈ (N.handle i).source := h0 i ▸ hp
  exact ⟨(N.handle i).map_source h2, by simpa [(N.handle i).left_inv h2] using hr,
    by simpa [(N.handle i).left_inv h2] using hp⟩

theorem exchange_handle {i h : Fin g ⊕ Fin g} (r : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 B) : N.exchange i h r (N.handle i p) = N.handle h p := by
  change N.handle h ((N.handle i).symm (N.handle i p)) = _
  rw [(N.handle i).left_inv ((N.isScaled i).source_eq ▸ hp)]

/-- **The exchange of handles** carries frames to each other which are the same combinations of the
frame of the handles. -/
theorem isFrameIdentification_exchange (hμ : μ ≠ 0) {i h : Fin g ⊕ Fin g} {r : ℝ}
    {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : ∀ p ∈ ball 0 r, frameMatrix N.isFrame e (N.handle i p) =
      frameMatrix N.isFrame e' (N.handle h p)) :
    IsFrameIdentification e e' (N.exchange i h r) := by
  have hs (j) := (N.isScaled j).isSmoothChart
  have h0 (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  have hd (j) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
      MDifferentiableAt (𝓡 3) (𝓡 3) (N.handle j) p :=
    ((hs j).contMDiffOn.contMDiffAt ((N.handle j).open_source.mem_nhds
      (h0 j ▸ hp))).mdifferentiableAt (by simp)
  have hc (i h : Fin g ⊕ Fin g) : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (N.exchange i h r)
      (N.exchange i h r).source := by
    refine (hs h).contMDiffOn.comp ((hs i).contMDiffOn_symm.mono fun x hx => ?_) fun x hx => ?_
    · obtain ⟨p, hp, -, rfl⟩ := N.mem_source_exchange.1 hx
      exact (N.handle i).map_source (h0 i ▸ hp)
    · obtain ⟨p, hp, -, rfl⟩ := N.mem_source_exchange.1 hx
      change (N.handle i).symm (N.handle i p) ∈ (N.handle h).source
      rw [(N.handle i).left_inv (h0 i ▸ hp), h0]
      exact hp
  refine ⟨hc i h, ?_, fun x hx k => ?_⟩
  · have h1 {y : M} (hy : y ∈ (N.exchange i h r).target) : ∃ p ∈ ball 0 B, N.handle h p = y := by
      obtain ⟨p, hp, -, hpx⟩ := N.mem_source_exchange.1 ((N.exchange i h r).map_target hy)
      exact ⟨p, hp, by rw [← N.exchange_handle r hp, hpx, (N.exchange i h r).right_inv hy]⟩
    refine (hs i).contMDiffOn.comp ((hs h).contMDiffOn_symm.mono fun y hy => ?_) fun y hy => ?_
    · obtain ⟨p, hp, rfl⟩ := h1 hy
      exact (N.handle h).map_source (h0 h ▸ hp)
    · obtain ⟨p, hp, rfl⟩ := h1 hy
      change (N.handle h).symm (N.handle h p) ∈ (N.handle i).source
      rw [(N.handle h).left_inv (h0 h ▸ hp), h0]
      exact hp
  · obtain ⟨p, hp, hr, rfl⟩ := N.mem_source_exchange.1 hx
    have h2 := Filter.EventuallyEq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
      (show N.exchange i h r ∘ N.handle i =ᶠ[𝓝 p] N.handle h from
        (isOpen_ball.eventually_mem hp).mono fun q hq => N.exchange_handle r hq)
    rw [mfderiv_comp p (((hc i h).contMDiffAt ((N.exchange i h r).open_source.mem_nhds
      hx)).mdifferentiableAt (by simp)) (hd i hp)] at h2
    have h3 (j : Fin 3) : mfderiv (𝓡 3) (𝓡 3) (N.exchange i h r) (N.handle i p)
        (N.frame j (N.handle i p)) = N.frame j (N.exchange i h r (N.handle i p)) := by
      have h4 (l) : N.frame j (N.handle l p) =
          μ⁻¹ • mfderiv (𝓡 3) (𝓡 3) (N.handle l) p (H.frame j p) := by
        rw [(N.isScaled l).mfderiv_frame p hp j, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [N.exchange_handle r hp, h4 h, h4 i]
      exact (map_smul (mfderiv (𝓡 3) (𝓡 3) (N.exchange i h r) (N.handle i p)) _ _).trans
        (congrArg (μ⁻¹ • ·) (DFunLike.congr_fun h2 (H.frame j p)))
    rw [← sum_frameMatrix_smul N.isFrame e, ← sum_frameMatrix_smul N.isFrame e', he p hr,
      N.exchange_handle r hp]
    refine (map_sum (mfderiv (𝓡 3) (𝓡 3) (N.exchange i h r) (N.handle i p)) _ _).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    refine (map_smul (mfderiv (𝓡 3) (𝓡 3) (N.exchange i h r) (N.handle i p)) _ _).trans ?_
    rw [h3, N.exchange_handle r hp]

end AlignedField

end SeibergWitten.HeegaardPlug
