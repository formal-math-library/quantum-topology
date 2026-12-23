import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Squares.Bottom
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.Analysis.Convex.Contractible

/-!
# The bottom of a square and the rim of the mouth

In the piece the bottom arc of a square is homotopic to no arc on the rim of the mouth with the same
ends: the two would make a curve on the edge of the core that bounds a disc in the piece and is not
on the mouth.

## Main results

* `Canon.Sutured.Frame.not_homotopic_bottom`
* `Canon.Sutured.Frame.isSimplyConnected_preimage_side`
* `Canon.Sutured.Frame.isSimplyConnected_preimage_disc`
* `Canon.Sutured.Frame.isSimplyConnected_preimage_image`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff unitInterval Real

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] {O : Set N} {P : Piece N} (F : Frame O P)

omit [T2Space N] in
/-- A simply connected part of the piece is simply connected in it. -/
theorem isSimplyConnected_preimage_side {S : Set N} (hS : IsSimplyConnected S)
    (hSP : S ⊆ P.side) : IsSimplyConnected (Subtype.val ⁻¹' S : Set P.side) := by
  rwa [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_val,
    inter_eq_right.2 hSP]

/-- An injective image of a compact convex set in the piece is simply connected in it. -/
theorem isSimplyConnected_preimage_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKn : K.Nonempty) {f : E → N} (hf : ContinuousOn f K) (hfi : InjOn f K)
    (hfP : f '' K ⊆ P.side) : IsSimplyConnected (Subtype.val ⁻¹' (f '' K) : Set P.side) := by
  refine isSimplyConnected_preimage_side ?_ hfP
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have := hKc.contractibleSpace hKn
  let h : K ≃ₜ f '' K := Continuous.homeoOfEquivCompactToT2 (f := hfi.bijOn_image.equiv f)
    ((continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _)
  exact h.symm.toHomotopyEquiv.simplyConnectedSpace

omit [T2Space N] in
/-- A disc of a frame is simply connected in the piece. -/
theorem isSimplyConnected_preimage_disc {x : N} (hx : x ∈ discSet P F.core F.disc) :
    IsSimplyConnected
      (Subtype.val ⁻¹' connectedComponentIn (discSet P F.core F.disc) x : Set P.side) := by
  refine isSimplyConnected_preimage_side ?_
    ((connectedComponentIn_subset _ _).trans fun y hy => hy.1.1)
  obtain ⟨d⟩ := F.isDisc x hx
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  exact d.toHomotopyEquiv.simplyConnectedSpace

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- The bottom arc of a square is not homotopic in the piece to an arc on the rim of the mouth. -/
theorem not_homotopic_bottom {i : Fin F.card} {D : Set N} (hD : D ⊆ discSet P F.core F.disc)
    (β : Icc (0 : ℝ) 1 ≃ₜ ↥(D ∩ {y | F.core i y = 0}))
    (hβh : ∀ t, P.height (β t) = 0 → (t : ℝ) = 0 ∨ (t : ℝ) = 1) {a b : P.side} (pβ pm : Path a b)
    (hβ : ∀ t, (pβ t : N) = β t) (hmh : ∀ t, P.height (pm t : N) = 0)
    (hmk : ∀ t, F.core i (pm t : N) = 0) (hminj : Injective pm) : ¬ pβ.Homotopic pm := by
  intro hβm
  set γ := (pβ.trans pm.symm).circleCurve
  have hnull : γ.Nullhomotopic := by
    refine ⟨a, ?_⟩
    have hc : (Path.refl a).circleCurve = ContinuousMap.const Circle a :=
      ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
      exact Path.circleCurve_exp _ _
    exact hc ▸ homotopic_circleCurve ((hβm.hcomp (Path.Homotopic.refl pm.symm)).trans
      ⟨(Path.Homotopy.reflTransSymm pm).symm⟩)
  obtain ⟨f, hf, hfP, hfe⟩ := Chartwise.exists_disc_of_nullhomotopic γ hnull
  have hcir : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t : I, (Circle.exp (2 * π * t) : ℂ) = z ∧
      f z = ((pβ.trans pm.symm) t : N) := fun z hz => by
    obtain ⟨t, ht⟩ := surjective_exp_two_pi
      ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩
    have ht' : (Circle.exp (2 * π * t) : ℂ) = z := congrArg Subtype.val ht
    refine ⟨t, ht', ?_⟩
    rw [← ht', hfe]
    exact congrArg Subtype.val (Path.circleCurve_exp _ t)
  have hmix : ∀ s t, (pβ s : N) = pm t → ((s : ℝ) = 0 ∧ (t : ℝ) = 0) ∨
      ((s : ℝ) = 1 ∧ (t : ℝ) = 1) := fun s t h => by
    rcases hβh s (by rw [← hβ, h]; exact hmh t) with h0 | h0
    · refine .inl ⟨h0, ?_⟩
      obtain rfl : s = 0 := Subtype.ext h0
      rw [show t = 0 from hminj (Subtype.ext (h.symm.trans (by rw [pβ.source, pm.source])))]
      rfl
    · refine .inr ⟨h0, ?_⟩
      obtain rfl : s = 1 := Subtype.ext h0
      rw [show t = 1 from hminj (Subtype.ext (h.symm.trans (by rw [pβ.target, pm.target])))]
      rfl
  have hinj : InjOn f (sphere 0 1) := fun z hz z' hz' h => by
    obtain ⟨s, rfl, hs⟩ := hcir z hz
    obtain ⟨t, rfl, ht⟩ := hcir z' hz'
    rw [hs, ht, Path.trans_apply, Path.trans_apply] at h
    have h01 : ∀ {s t : ℝ}, s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) →
        (Circle.exp (2 * π * s) : ℂ) = Circle.exp (2 * π * t) := fun hst => by
      rcases hst with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    refine h01 ?_
    split_ifs at h with hs' ht' ht'
    · left
      rw [hβ, hβ] at h
      have := congrArg Subtype.val (β.injective (Subtype.ext h))
      simp only at this
      linarith
    · rw [Path.symm_apply] at h
      rcases hmix _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [unitInterval.coe_symm_eq] at h1 h2
      · right; left; constructor <;> linarith
      · left; linarith
    · rw [Path.symm_apply] at h
      rcases hmix _ _ h.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [unitInterval.coe_symm_eq] at h1 h2
      · right; right; constructor <;> linarith
      · left; linarith
    · left
      rw [Path.symm_apply, Path.symm_apply] at h
      have := congrArg Subtype.val (hminj (Subtype.ext h))
      simp only [unitInterval.coe_symm_eq] at this
      linarith
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, F.core i (f z) = 0 ∧
      (0 < P.height (f z) → F.disc (f z) = 1) := fun z hz => by
    obtain ⟨t, -, ht⟩ := hcir z hz
    obtain ⟨s, hs⟩ : ∃ s, f z = (pβ s : N) ∨ f z = (pm s : N) := by
      rw [ht, Path.trans_apply]
      split_ifs
      exacts [⟨_, .inl rfl⟩, ⟨_, .inr rfl⟩]
    rcases hs with hs | hs <;> rw [hs]
    · rw [hβ]
      exact ⟨(β s).2.2, fun _ => (hD (β s).2.1).2⟩
    · exact ⟨hmk s, fun h => absurd (hmh s) h.ne'⟩
  let τ : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have hτ : (Circle.exp (2 * π * τ) : ℂ) ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have hzero := F.height_eq_zero_of_injOn_rim i hf hfP hinj (fun z hz => (hrim z hz).1)
    (fun z hz => (hrim z hz).2) _ hτ
  rw [hfe, show γ (Circle.exp (2 * π * τ)) = (pβ.trans pm.symm) τ from Path.circleCurve_exp _ τ,
    Path.trans_apply, dif_pos (by norm_num [τ] : (τ : ℝ) ≤ 1 / 2), hβ] at hzero
  rcases hβh _ hzero with h | h <;> norm_num [τ] at h

end Canon.Sutured.Frame

end
