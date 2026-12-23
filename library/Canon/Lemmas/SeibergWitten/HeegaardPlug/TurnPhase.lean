/-
The phase of one turn about a handle.
-/
import Canon.Lemmas.MonopoleFloer.Copies.TransportMatrices
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantData

/-!
# The phase of one turn

In a turn about a handle an isotopy carries a field to copies of itself, and the spinors follow it.
At the end nothing has moved in the middle of the handles, but parallel transport has turned the
spinors there by a phase, which is the same for all turns. It is undone along the way.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_turnPhase`
-/

open Filter HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion Topology
open private AlignedField.copyTurn_handle axisTurn axisTurn_zero norm_axisTurn from
  Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedHandles

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {S : Type*}
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → Y} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A₀ : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The frames of the copies in a turn, with the opposite signs. -/
private def copyFrame (K : ℝ × ℝ → ExactField o) (u : ℝ) : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y :=
  fun l y => -(K (3 + u, 0)).frame l y

variable {N : AlignedField F A₀ H P ν ε δ μ B} {y : SymmetricProductSpace S g}
  {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ} {G₀ Z₀ Z₁ : ExactField o}
  {Θ : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {K K' : ℝ × ℝ → ExactField o} {m : Y → Fin 3 → ℝ}
  {Ψ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {A : ℝ → Y → Matrix (Fin 3) (Fin 3) ℝ} {ψ : ℝ → ℝ}

/-- The matrices of the copies in a turn. -/
private theorem exists_matrix [CompactSpace Y] [T2Space Y]
    (h : N.IsTurnWay y x j ζ G₀ Z₀ Z₁ Θ K K') (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm0 : ∀ y, m y ≠ 0) : ∃ A : ℝ → Y → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ u y i, mfderiv (𝓡 3) (𝓡 3) (copyTurn (Θ 0) id u).symm y (copyFrame K u i y) =
        ∑ k, A u y i k • copyFrame K 0 k ((copyTurn (Θ 0) id u).symm y)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y =>
        (A p.1 (copyTurn (Θ 0) id p.1 p.2))ᵀ *ᵥ m (copyTurn (Θ 0) id p.1 p.2)) ∧
      ∀ {ψ : ℝ → ℝ} (_ : ψ 0 = 0) {ξ : ℝ → Y → ℝ} {I : ℝ → PairIso Y Y}
        (_ : IsPhasedFamily m (fun v => copyFrame K (ψ v)) (copyTurn (Θ 0) ψ) ξ I) (v : ℝ) (y : Y),
        A (ψ v) y * (A (ψ v) y)ᵀ = 1 ∧ (∀ a, (I v).form y a = A (ψ v) y *ᵥ a) ∧
          ∀ p, (I v).spinor (copyTurn (Θ 0) ψ v y) p = rotQ (A (ψ v) (copyTurn (Θ 0) ψ v y))
            (p * ((Real.cos (ξ v y) + Real.sin (ξ v y) * imQ (m y)) *
              turnAlong (fun r => (A (ψ r) (copyTurn (Θ 0) ψ r y))ᵀ *ᵥ
                m (copyTurn (Θ 0) ψ r y)) v)) := by
  obtain ⟨P, h1, rfl, -⟩ := (h.isVariantFamily.comp (m := fun u : ℝ => (3 + u, (0 : ℝ)))
    ((contDiff_const.add contDiff_id).prodMk contDiff_const)).exists_dataPath hm hm0 0
  rw [show copyFrame K = P.frame from funext fun u => (h1 u).symm]
  have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y =>
      (1 - p.1, (Θ 0 1).symm p.2) :=
    ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      ((Θ 0 1).symm.contMDiff.comp contMDiff_snd)
  exact exists_matrix_transport (Ψ := copyTurn (Θ 0) id)
    ((h.isCopyWay.isIsotopy _ (.inl rfl)).1.comp h2) P

/-- A turn with the matrices `A` of its copies, which are orthogonal at the times `ψ`. -/
private def HasMatrices (N : AlignedField F A₀ H P ν ε δ μ B) (m : Y → Fin 3 → ℝ)
    (j : Fin g ⊕ Fin g) (Ψ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (A : ℝ → Y → Matrix (Fin 3) (Fin 3) ℝ)
    (ψ : ℝ → ℝ) : Prop :=
  ∃ (y : SymmetricProductSpace S g) (x : Fin g ⊕ Fin g → ℝ) (ζ : ℝ) (G₀ Z₀ Z₁ : ExactField o)
    (Θ : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (K K' : ℝ × ℝ → ExactField o),
    N.IsTurnWay y x j ζ G₀ Z₀ Z₁ Θ K K' ∧ Z₁.frame = N.frame ∧ Ψ = copyTurn (Θ 0) id ∧
    (∀ u y i, mfderiv (𝓡 3) (𝓡 3) (Ψ u).symm y (copyFrame K u i y) =
      ∑ k, A u y i k • copyFrame K 0 k ((Ψ u).symm y)) ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y =>
      (A p.1 (Ψ p.1 p.2))ᵀ *ᵥ m (Ψ p.1 p.2)) ∧
    ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧ ∀ v y, A (ψ v) y * (A (ψ v) y)ᵀ = 1

/-- At its ends the turn has the matrix one in the middle of the handles. -/
private theorem matrix_ends (h : N.IsTurnWay y x j ζ G₀ Z₀ Z₁ Θ K K') (hB : H.radius 0 ≤ B)
    (hA : ∀ u y i, mfderiv (𝓡 3) (𝓡 3) (copyTurn (Θ 0) id u).symm y (copyFrame K u i y) =
      ∑ k, A u y i k • copyFrame K 0 k ((copyTurn (Θ 0) id u).symm y)) (k : Fin g ⊕ Fin g)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
    (copyTurn (Θ 0) id 1 (N.handle k p) = N.handle k p ∧ A 1 (N.handle k p) = 1) ∧
      ∀ y, A 0 y = 1 := by
  have h1 : Θ 0 0 = Diffeomorph.refl (𝓡 3) Y ∞ := (h.isCopyWay.isIsotopy _ (.inl rfl)).2.1
  have h2 := (h.eventually_turn_eq hB k hp).self_of_nhds.1
  refine ⟨⟨?_, h.rotation_eq_one hB k hp (Ψ := (copyTurn (Θ 0) id 1).symm) (fun z => ?_)
    fun i => ?_⟩, fun y => ?_⟩
  · change Θ 0 (1 - 1) ((Θ 0 1).symm _) = _
    rw [sub_self, h1]
    exact (Θ 0 1).injective (((Θ 0 1).apply_symm_apply _).trans h2.symm)
  · change Θ 0 1 ((Θ 0 (1 - 1)).symm z) = _
    rw [sub_self, h1]
    rfl
  · have h3 := hA 1 (N.handle k p) i
    simpa only [copyFrame, add_zero, show (3 : ℝ) + 1 = 4 by norm_num] using h3
  · have h3 : ⇑(copyTurn (Θ 0) id 0).symm = id := funext fun z => by
      change Θ 0 1 ((Θ 0 (1 - 0)).symm z) = z
      rw [sub_zero]
      exact (Θ 0 1).apply_symm_apply z
    have h4 (z : Y) (hz : z = y) (i : Fin 3) (h5 : (-(K (3 + 0, 0)).frame i y :
        EuclideanSpace ℝ (Fin 3)) = ∑ k, A 0 y i k • -(K (3 + 0, 0)).frame k z) :
        (K (3 + 0, 0)).frame i y = ∑ k, A 0 y i k • (K (3 + 0, 0)).frame k y := by
      subst hz
      simp only [smul_neg, Finset.sum_neg_distrib] at h5
      exact neg_injective h5
    rw [← frameMatrix_eq_of_forall_eq_sum_smul (K (3 + 0, 0)).isFrame fun i =>
      h4 _ (congrFun h3 y) i ?_, frameMatrix_self]
    refine Eq.trans ?_ (hA 0 y i)
    rw [h3, mfderiv_id]
    rfl

variable (hB : H.radius 0 ≤ B) (hmN : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0])
include hB hmN

/-- In the middle of the handles the direction stays constant. -/
private theorem HasMatrices.direction_eq (h : N.HasMatrices m j Ψ A ψ) (u : ℝ) (k : Fin g ⊕ Fin g)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (H.radius 0)) :
    m (Ψ u (N.handle k p)) = ![-1, 0, 0] := by
  obtain ⟨y, x, ζ, G₀, Z₀, Z₁, Θ, K, K', h, -, rfl, -⟩ := h
  rw [AlignedField.copyTurn_handle hB h.isFullTurn id u k hp]
  refine hmN k _ ((N.handle k).map_source ((N.isScaled k).source_eq ▸ ball_subset_ball hB ?_))
  rwa [mem_ball_zero_iff, norm_axisTurn, ← mem_ball_zero_iff]

variable (h0 : 0 < H.radius 0) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include h0 hm1

/-- **The smooth angle** of one turn. -/
private theorem HasMatrices.exists_angle (h : N.HasMatrices m j Ψ A ψ) :
    ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ θ (ball 0 (H.radius 0)) ∧
      ∀ p ∈ ball 0 (H.radius 0), turnAlong (fun u => (A u (Ψ u (N.handle j p)))ᵀ *ᵥ
        m (Ψ u (N.handle j p))) 1 = Real.cos (θ p) + Real.sin (θ p) * imQ ![-1, 0, 0] := by
  have h1 (u) {p} := h.direction_eq hB hmN u j (p := p)
  obtain ⟨y, x, ζ, G₀, Z₀, Z₁, Θ, K, K', h, hZ, rfl, hA, hn, hψ, hψ0, hψ1, hAψ⟩ := h
  have hs : ball 0 (H.radius 0) ⊆ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ ball_subset_ball hB
  let n (p : EuclideanSpace ℝ (Fin 3)) (u : ℝ) : Fin 3 → ℝ :=
    (A u (copyTurn (Θ 0) id u (N.handle j p)))ᵀ *ᵥ m (copyTurn (Θ 0) id u (N.handle j p))
  have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p => turnAlong (n p) 1) (ball 0 (H.radius 0)) :=
    (contMDiff_turnAlong hn).comp_contMDiffOn (f := fun p => ((1 : ℝ), N.handle j p))
      (contMDiffOn_const.prodMk ((N.isScaled j).isSmoothChart.contMDiffOn.mono hs))
  have h3 (p) (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (H.radius 0)) :
      Quaternion.normSq (turnAlong (n p) 1) = 1 ∧
        turnAlong (n p) 1 * imQ ![-1, 0, 0] = imQ ![-1, 0, 0] * turnAlong (n p) 1 := by
    have h4 : ContDiff ℝ ∞ (n p) := (hn.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    have h5 : turnAlong (n p) 1 = turnAlong (fun v => n p (ψ v)) 1 := by
      rw [turnAlong_comp h4 hψ hψ0, hψ1]
    have h6 (v : ℝ) : n p (ψ v) ⬝ᵥ n p (ψ v) = 1 := by
      simp only [n]
      nth_rw 1 [Matrix.mulVec_transpose]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hAψ, Matrix.one_mulVec, hm1]
    obtain ⟨⟨h7, h8⟩, h9⟩ := matrix_ends h hB hA j hp
    have h10 : n p (ψ 0) = ![-1, 0, 0] := by
      simp only [n, hψ0, h9, Matrix.transpose_one, Matrix.one_mulVec, h1 0 hp]
    have h11 : n p (ψ 1) = n p (ψ 0) := by
      rw [h10]
      simp only [n, hψ1, h7, h8, Matrix.transpose_one, Matrix.one_mulVec]
      rw [← h7, h1 1 hp]
    rw [h5, ← h10]
    exact ⟨normSq_turnAlong (h4.comp hψ) h6 1, turnAlong_mul_imQ (h4.comp hψ) h6 h11⟩
  exact exists_angle_of_commute isOpen_ball ((convex_ball _ _).starConvex (mem_ball_self h0))
    ⟨0, mem_ball_self h0⟩ h2.contDiffOn (fun p hp => (h3 p hp).1)
    (by simp [dotProduct, Fin.sum_univ_three]) fun p hp => (h3 p hp).2

/-- **The angle is the same** for all turns. -/
private theorem exists_common_angle (hμ : μ ≠ 0) :
    ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ θ (ball 0 (H.radius 0)) ∧
      ∀ {j Ψ A ψ}, N.HasMatrices m j Ψ A ψ → ∀ p ∈ ball 0 (H.radius 0), turnAlong (fun v =>
        (A (ψ v) (Ψ (ψ v) (N.handle j p)))ᵀ *ᵥ m (Ψ (ψ v) (N.handle j p))) 1 =
          Real.cos (θ p) + Real.sin (θ p) * imQ ![-1, 0, 0] := by
  by_cases hex : ∃ j Ψ A ψ, N.HasMatrices m j Ψ A ψ
  · obtain ⟨j, Ψ, A, ψ, h⟩ := hex
    obtain ⟨θ, hθ, hq⟩ := h.exists_angle hB hmN h0 hm1
    refine ⟨θ, hθ, fun {j' Ψ' A' ψ'} h' p hp => ?_⟩
    have h1 (u) := h.direction_eq hB hmN u j hp
    have h2 (u) := h'.direction_eq hB hmN u j' hp
    obtain ⟨y, x, ζ, G₀, Z₀, Z₁, Θ, K, K', h, hZ, rfl, hA, hn, -⟩ := h
    obtain ⟨y', x', ζ', G₀', Z₀', Z₁', Θ', K₁, K₁', h', hZ', rfl, hA', -, hψ, hψ0, hψ1, -⟩ := h'
    have h3 (u : ℝ) : A' u (copyTurn (Θ' 0) id u (N.handle j' p)) =
        A u (copyTurn (Θ 0) id u (N.handle j p)) :=
      h'.rotation_eq_rotation hμ hB hZ' h hZ (ψ := id) (ψ' := id) rfl rfl hp rfl rfl (hA' u _)
        (hA u _)
    have h4 : ContDiff ℝ ∞ fun u => (A u (copyTurn (Θ 0) id u (N.handle j p)))ᵀ *ᵥ
        m (copyTurn (Θ 0) id u (N.handle j p)) :=
      (hn.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    simp only [h1] at h4
    simp only [← hq p hp, h3, h1, h2]
    rw [turnAlong_comp h4 hψ hψ0, hψ1]
  · push Not at hex
    exact ⟨0, contDiffOn_const, fun h => absurd h (hex _ _ _ _)⟩

omit hB hmN h0 hm1 in
/-- The phase back along a closed path. -/
private theorem phase_mul_phase {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    ((Real.cos (-θ) + Real.sin (-θ) * imQ n) * (Real.cos θ + Real.sin θ * imQ n) : ℍ[ℝ]) = 1 := by
  have h1 : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hn
  rw [Real.cos_neg, Real.sin_neg]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · linear_combination Real.cos_sq_add_sin_sq θ + Real.sin θ ^ 2 * h1
  all_goals ring

omit h0 in
/-- **The phase** of one turn about a handle: it is a function `φ` of the handle, the same one for
all turns, which makes the last copy the identity near the exchange. -/
theorem exists_turnPhase [CompactSpace Y] [T2Space Y] (hμ : μ ≠ 0) {s : FineScale w d}
    (hs : s.right + s.room ≤ H.radius 0) (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ, ∀ {y : SymmetricProductSpace S g}
      {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ} {G₀ Z₀ Z₁ : ExactField o}
      {Θ : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {K K' : ℝ × ℝ → ExactField o}
      (_ : N.IsTurnWay y x j ζ G₀ Z₀ Z₁ Θ K K') (_ : Z₁.frame = N.frame), ∃ ξ : ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (fun p : ℝ × Y => ξ p.1 p.2) ∧ (∀ y, ξ 0 y = 0) ∧
      (∀ v k, ∀ p ∈ ball 0 (H.radius 0), ξ v (N.handle k p) = if k = j then φ v p else 0) ∧
      ∀ {ψ : ℝ → ℝ} (_ : ContDiff ℝ ∞ ψ) (_ : ψ 0 = 0) (_ : ψ 1 = 1) {I : ℝ → PairIso Y Y}
        (_ : IsPhasedFamily m (fun v l y => -(K (3 + ψ v, 0)).frame l y) (copyTurn (Θ 0) ψ) ξ I),
        ∀ y ∈ N.exchangeRoom s, (I 1).map y = y ∧ (∀ a, (I 1).form y a = a) ∧
          ∀ p, (I 1).spinor y p = p := by
  have h0 : 0 < H.radius 0 := by linarith [s.nine_le_room, s.right_pos]
  obtain ⟨θ, hθ, hq⟩ := exists_common_angle hB hmN h0 hm1 hμ
  have hbox : IsClosed s.roomBox :=
    (isClosed_Icc.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0)).inter
      (isClosed_Iic.preimage
        (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 ^ 2 + p 2 ^ 2))
  have hball : s.roomBox ⊆ ball 0 (H.radius 0) := s.roomBox_subset.trans (ball_subset_ball hs)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := H.radius 0)).isClosed_compl hbox
    (disjoint_compl_left_iff_subset.2 hball)
  let f (p : EuclideanSpace ℝ (Fin 3)) : ℝ := -(χ p * θ p)
  have hf1 : tsupport f ⊆ ball 0 (H.radius 0) := fun p hp => by
    by_contra h
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hp
    exact (hχ0.filter_mono (nhds_le_nhdsSet h)).mono fun q hq => by simp [f, hq]
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ ball 0 (H.radius 0)
    · exact (χ.contMDiff.contDiff.contDiffAt.mul (hθ.contDiffAt (isOpen_ball.mem_nhds hp))).neg
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hf1 h))
  refine ⟨fun v p => v * f p, fun {y x j ζ G₀ Z₀ Z₁ Θ K K'} h hZ => ⟨fun v =>
    v • N.coreFunction fun k p => if k = j then f p else 0, ?_, fun y => zero_mul _,
    fun v k p hp => ?_, fun {ψ} hψ hψ0 hψ1 {I} hI z hz => ?_⟩⟩
  · refine contMDiff_fst.mul ((N.contMDiff_coreFunction hB (fun k => ?_) fun k => ?_).comp
      contMDiff_snd)
    · by_cases hk : k = j
      · simpa only [hk, if_true] using hf1
      · simp [hk, tsupport]
    · by_cases hk : k = j
      · simpa only [hk, if_true] using hf
      · simpa only [hk, if_false] using contDiff_const
  · change v * N.coreFunction _ _ = _
    rw [N.coreFunction_handle (ball_subset_ball hB hp), mul_ite, mul_zero]
  obtain ⟨k, p, -, hp, rfl⟩ := N.exists_of_roomCutoff_ne_zero s
    ((interior_subset hz : z ∈ {y | N.roomCutoff s y = 1}).trans_ne one_ne_zero)
  have hp' := s.tsupport_roomPart_subset (subset_tsupport _ hp)
  have hpH := hball hp'
  obtain ⟨A, hA, hn, hI'⟩ := exists_matrix h hm fun y h => by simpa [h] using hm1 y
  have h1 : N.HasMatrices m j (copyTurn (Θ 0) id) A ψ := ⟨y, x, ζ, G₀, Z₀, Z₁, Θ, K, K', h, hZ, rfl,
    hA, hn, hψ, hψ0, hψ1, fun v y => (hI' hψ0 hI v y).1⟩
  obtain ⟨⟨h2, h3⟩, -⟩ := matrix_ends h hB hA k hpH
  have h4 : copyTurn (Θ 0) ψ 1 = copyTurn (Θ 0) id 1 := by
    rw [copyTurn, copyTurn, hψ1]
    rfl
  obtain ⟨-, h5, h6⟩ := hI' hψ0 hI 1 (N.handle k p)
  rw [hψ1, h3] at h5
  rw [h4, h2, hψ1, h3] at h6
  refine ⟨?_, fun a => by rw [h5, Matrix.one_mulVec], fun q => ?_⟩
  · refine (DFunLike.congr_fun (hI.map_eq 1) _).trans ((copyTurn (Θ 0) ψ 1).injective ?_)
    exact ((copyTurn (Θ 0) ψ 1).apply_symm_apply _).trans (h4 ▸ h2.symm)
  rw [h6, rotQ_one, hmN k _ ((N.handle k).map_source ((N.isScaled k).source_eq ▸
    ball_subset_ball hB hpH))]
  change q * ((Real.cos (1 * N.coreFunction _ _) + Real.sin (1 * N.coreFunction _ _) * _) * _) = q
  rw [N.coreFunction_handle (ball_subset_ball hB hpH), one_mul]
  obtain rfl | hk := eq_or_ne k j
  · have h7 : f p = -θ p := by simp only [f, hχ1.self_of_nhdsSet p hp', one_mul]
    rw [if_pos rfl, h7]
    refine (congrArg (fun w : ℍ[ℝ] => q * ((Real.cos (-θ p) + Real.sin (-θ p) *
      imQ ![-1, 0, 0]) * w)) (hq h1 p hpH)).trans ?_
    rw [phase_mul_phase (by simp [dotProduct, Fin.sum_univ_three]), mul_one]
  -- in the other handles the path is constant
  have h7 (v : ℝ) : (A (ψ v) (copyTurn (Θ 0) ψ v (N.handle k p)))ᵀ *ᵥ
      m (copyTurn (Θ 0) ψ v (N.handle k p)) = ![-1, 0, 0] := by
    have h8 : copyTurn (Θ 0) ψ v (N.handle k p) = N.handle k p := by
      rw [AlignedField.copyTurn_handle hB h.isFullTurn ψ v k hpH, if_neg hk, axisTurn_zero]
    have h9 := h1.direction_eq hB hmN (ψ v) k hpH
    rw [h8, h.rotation_eq_one_of_ne hμ hB hZ (ψ := id) hk hpH fun i => hA (ψ v) _ i,
      Matrix.transpose_one, Matrix.one_mulVec]
    exact (congrArg m h8).symm.trans h9
  have h8 : turnAlong (fun _ => ![-1, 0, 0]) 1 = 1 :=
    (turnAlong_comp (n := fun _ => ![-1, 0, 0]) contDiff_const (ψ := 0) contDiff_const rfl
      1).trans (turnAlong_zero contDiff_const)
  simp only [h7, h8, if_neg hk, Real.cos_zero, Real.sin_zero, Quaternion.coe_one,
    Quaternion.coe_zero, zero_mul, add_zero, mul_one]

end SeibergWitten.HeegaardPlug.AlignedField
