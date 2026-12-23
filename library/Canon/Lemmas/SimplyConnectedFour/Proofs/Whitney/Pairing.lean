/-
Pairings of crossings of opposite signs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Signs
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.SpinNear
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Pairings of crossings of opposite signs

Signs with a given sum are paired off up to that number.  Two crossings along fibres in one pair
of charts which differ in the sign along the sphere differ in the sign along the fibre too, as
the change of charts keeps or reverses the orientation everywhere.

## Main results

* `SimplyConnectedFour.exists_sign_pairing`: the pairing.
* `SimplyConnectedFour.det_fibre_mul_neg`: the signs along the fibres.
-/

open Set Function Filter Topology Metric Module HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- Pairing signs of which at least half are `ε`. -/
private theorem exists_sign_pairing_of_le {α : Type} (P : Finset α) (s : α → ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hs : ∀ x ∈ P, s x = ε ∨ s x = -ε)
    (hle : (P.filter fun x => s x = -ε).card ≤ (P.filter fun x => s x = ε).card) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → α), Injective (Sum.elim a b) ∧
      (∀ i, a i ∈ P ∧ b i ∈ P ∧ s (a i) + s (b i) = 0) ∧
      ((P : Set α) \ range (Sum.elim a b)).ncard = (∑ x ∈ P, s x).natAbs := by
  classical
  set Pp := P.filter fun x => s x = ε with hPp
  set Pm := P.filter fun x => s x = -ε with hPm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥Pm) (β := ↥Pp) (by simpa using hle)
  have hne : ∀ x ∈ P, s x = ε → s x ≠ -ε := fun x _ h h' => by omega
  have hinj : Injective (fun i : ↥Pm => ((e i : ↥Pp) : α)) :=
    Subtype.val_injective.comp e.injective
  refine ⟨↥Pm, inferInstance, Subtype.val, fun i => (e i).1, ?_, fun i => ?_, ?_⟩
  · refine Injective.sumElim Subtype.val_injective hinj fun i j h => ?_
    have h1 := (Finset.mem_filter.1 i.2)
    have h2 := (Finset.mem_filter.1 (e j).2)
    exact hne _ h2.1 h2.2 (h ▸ h1.2)
  · have h1 := (Finset.mem_filter.1 i.2)
    have h2 := (Finset.mem_filter.1 (e i).2)
    exact ⟨h1.1, h2.1, by rw [h1.2, h2.2]; ring⟩
  have hsplit : Pp ∪ Pm = P := by
    ext x
    simp only [hPp, hPm, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (hs x h).imp (And.intro h) (And.intro h)⟩
  have hdisj : Disjoint Pp Pm := Finset.disjoint_left.2 fun x h1 h2 =>
    hne x (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hsum : ∑ x ∈ P, s x = ((Pp.card : ℤ) - Pm.card) * ε := by
    rw [← hsplit, Finset.sum_union hdisj, Finset.sum_congr rfl fun x hx =>
      (Finset.mem_filter.1 hx).2, Finset.sum_congr rfl fun x hx => (Finset.mem_filter.1 hx).2]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hset : (P : Set α) \ range (Sum.elim (Subtype.val : ↥Pm → α) fun i : ↥Pm => ((e i : ↥Pp) : α)) =
      ↑(Pp \ Finset.univ.image fun i : ↥Pm => ((e i : ↥Pp) : α)) := by
    ext x
    simp only [Sum.elim_range, Subtype.range_coe_subtype, Set.mem_sdiff, Finset.coe_sdiff,
      Finset.coe_image, Finset.coe_univ, image_univ, mem_union, not_or]
    constructor
    · rintro ⟨hx, h1, h2⟩
      refine ⟨?_, h2⟩
      exact (Finset.mem_union.1 (hsplit.symm ▸ hx : x ∈ Pp ∪ Pm)).resolve_right h1
    · rintro ⟨hx, h2⟩
      exact ⟨(Finset.mem_filter.1 hx).1, Finset.disjoint_left.1 hdisj hx, h2⟩
  rw [hset, ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.image_subset_iff.2 fun i _ =>
    (e i).2), Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hsum,
    Int.natAbs_mul]
  rcases hε with rfl | rfl <;> simp <;> omega

/-- **Pairing signs.**  All but as many signs as their sum fall into pairs of opposite ones. -/
theorem exists_sign_pairing {α : Type} (P : Finset α) (s : α → ℤ)
    (hs : ∀ x ∈ P, s x = 1 ∨ s x = -1) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → α), Injective (Sum.elim a b) ∧
      (∀ i, a i ∈ P ∧ b i ∈ P ∧ s (a i) + s (b i) = 0) ∧
      ((P : Set α) \ range (Sum.elim a b)).ncard = (∑ x ∈ P, s x).natAbs := by
  rcases le_total (P.filter fun x => s x = -1).card (P.filter fun x => s x = 1).card with h | h
  · exact exists_sign_pairing_of_le P s (Or.inl rfl) hs h
  · exact exists_sign_pairing_of_le P s (Or.inr rfl) (fun x hx => by
      simpa using (hs x hx).symm) (by simpa using h)

/-! ### The signs along the fibres -/

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- The determinant of the change of charts has one sign. -/
private theorem det_transition_mul_pos (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    {o o' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {x y : ℂ × ℂ}
    (hx : chartTube F o x ∈ range (chartTube F' o'))
    (hy : chartTube F o y ∈ range (chartTube F' o')) :
    0 < (fderiv ℝ (tubeCoords F' o' ∘ chartTube F o) x).det *
      (fderiv ℝ (tubeCoords F' o' ∘ chartTube F o) y).det := by
  obtain ⟨o₁, hor⟩ := exists_orientation_preserves (hF.isLocalDiffeomorph_chartTube o)
  obtain ⟨o₂, hor'⟩ := exists_orientation_preserves (hF'.isLocalDiffeomorph_chartTube o')
  have key : ∀ z, chartTube F o z ∈ range (chartTube F' o') →
      (planesOrientation o₁).PreservesAt (planesOrientation o₂)
        (tubeCoords F' o' ∘ chartTube F o) z := fun z hz => by
    have hT : ∀ᶠ u in 𝓝 z, (chartTube F' o' ∘ (tubeCoords F' o' ∘ chartTube F o)) u =
        chartTube F o u := by
      filter_upwards [((hF'.isOpen_range_chartTube o').preimage
        (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous).mem_nhds hz] with u hu
      exact hF'.chartTube_tubeCoords hu
    refine Manifold.Orientation.PreservesAt.of_comp_left (hor' _)
      ((hor z).congr_of_eventuallyEq (hT.mono fun u hu => hu.symm)) ?_ ?_
    · exact (hF'.isLocalDiffeomorph_chartTube o').contMDiff.mdifferentiableAt (by simp)
    · exact ((contDiffAt_tubeCoords_chartTube hF hF' hz).differentiableAt
        (by simp)).mdifferentiableAt
  have hsign : ∀ z, chartTube F o z ∈ range (chartTube F' o') →
      (o₂ = o₁ → 0 < (fderiv ℝ (tubeCoords F' o' ∘ chartTube F o) z).det) ∧
        (o₂ = -o₁ → (fderiv ℝ (tubeCoords F' o' ∘ chartTube F o) z).det < 0) := fun z hz => by
    obtain ⟨A, hA, h⟩ := key z hz
    let A' : (ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ) := A
    have hd : LinearMap.det (A' : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
        (fderiv ℝ (tubeCoords F' o' ∘ chartTube F o) z).det := by
      refine congrArg LinearMap.det (LinearMap.ext fun v => ?_)
      rw [← mfderiv_eq_fderiv]
      exact hA v
    exact ⟨fun e => hd ▸ (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff A'
        A'.finrank_eq o₁).1 (h.trans e),
      fun e => hd ▸ (Manifold.Orientation.PreservesAt.reindex_map_eq_neg_iff A'
        A'.finrank_eq o₁).1 (h.trans e)⟩
  rcases _root_.Orientation.eq_or_eq_neg o₂ o₁ (Fintype.card_fin _) with e | e
  · exact mul_pos ((hsign x hx).1 e) ((hsign y hy).1 e)
  · exact mul_pos_of_neg_of_neg ((hsign x hx).2 e) ((hsign y hy).2 e)

/-- At a crossing along a fibre the determinant of the change of charts is that of the two
derivatives times a constant. -/
private theorem det_transition (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    {o o' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {z u : ℂ} {C D : ℂ →L[ℝ] ℂ}
    (h : IsCrossingAt F F' o o' z u C D) :
    (fderiv ℝ (tubeCoords F' o' ∘ chartTube F o) (z, 0)).det *
      LinearMap.det (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toLinearMap = C.det * D.det := by
  set T := fderiv ℝ (tubeCoords F' o' ∘ chartTube F o) (z, 0)
  have hr : chartTube F o (z, 0) ∈ range (chartTube F' o') := h.apply_eq ▸ mem_range_self _
  have hd : HasFDerivAt (tubeCoords F' o' ∘ chartTube F o) T (z, 0) :=
    ((contDiffAt_tubeCoords_chartTube hF hF' hr).differentiableAt (by simp)).hasFDerivAt
  have hil : HasFDerivAt (fun w : ℂ => (w, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℂ ℂ) z :=
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z)).congr_fderiv rfl
  have hir : HasFDerivAt (fun v : ℂ => (z, v)) (ContinuousLinearMap.inr ℝ ℂ ℂ) 0 :=
    ((hasFDerivAt_const z (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ))).congr_fderiv rfl
  have hC : ∀ v, (T (0, v)).1 = C v := fun v => congrArg (fun L : ℂ →L[ℝ] ℂ => L v)
    ((((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp _ hd).comp (f := fun v : ℂ => (z, v)) 0
      hir).unique h.hasFDerivAt_fibre)
  have hD : ∀ w, (T (w, 0)).2 = D w := fun w => congrArg (fun L : ℂ →L[ℝ] ℂ => L w)
    ((((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hd).comp
      (f := fun w : ℂ => (w, (0 : ℂ))) z hil).unique h.hasFDerivAt_normal)
  have hzero : ∀ v, (T (0, v)).2 = 0 := fun v => by
    have hN0 : (fun v : ℂ => crossingNormal F F' o o' (z, v)) =ᶠ[𝓝 0] fun _ => 0 := by
      have hc : ContinuousAt (fun v : ℂ => (z, v)) 0 := by fun_prop
      filter_upwards [hc.eventually h.fibre, hc.eventually
        (((hF'.isOpen_range_chartTube o').preimage
          (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous).mem_nhds hr)] with v hv hv'
      exact (hF'.chartTube_mem_core_iff o').1
        ((hF'.chartTube_tubeCoords hv').symm ▸ hv.2 rfl)
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v)
      (((((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _ hd).comp
        (f := fun v : ℂ => (z, v)) 0 hir).congr_of_eventuallyEq hN0.symm).unique
          (hasFDerivAt_const 0 0))
  let σ := (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toLinearMap
  let b := Complex.basisOneI
  let A : ℂ →ₗ[ℝ] ℂ :=
    (LinearMap.fst ℝ ℂ ℂ).comp ((T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp (LinearMap.inl ℝ ℂ ℂ))
  have hM : LinearMap.toMatrix (b.prod b) (b.prod b) ((T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp σ) =
      Matrix.fromBlocks (LinearMap.toMatrix b b (C : ℂ →ₗ[ℝ] ℂ)) (LinearMap.toMatrix b b A) 0
        (LinearMap.toMatrix b b (D : ℂ →ₗ[ℝ] ℂ)) := by
    have hσ : ∀ p : ℂ × ℂ, σ p = (p.2, p.1) := fun _ => rfl
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl,
        Module.Basis.prod_repr_inr, hσ, hC, hD, hzero, A]
  calc T.det * LinearMap.det σ
      = LinearMap.det ((T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp σ) := (LinearMap.det_comp _ _).symm
    _ = C.det * D.det := by
      rw [← LinearMap.det_toMatrix (b.prod b), hM, Matrix.det_fromBlocks_zero₂₁,
        LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- **Opposite signs along the sphere are opposite along the fibres.** -/
theorem det_fibre_mul_neg (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    {o o' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {z₁ z₂ u₁ u₂ : ℂ}
    {C₁ C₂ D₁ D₂ : ℂ →L[ℝ] ℂ} (h₁ : IsCrossingAt F F' o o' z₁ u₁ C₁ D₁)
    (h₂ : IsCrossingAt F F' o o' z₂ u₂ C₂ D₂) (hD : D₁.det * D₂.det < 0) :
    C₁.det * C₂.det < 0 := by
  have hr₁ : chartTube F o (z₁, 0) ∈ range (chartTube F' o') := h₁.apply_eq ▸ mem_range_self _
  have hr₂ : chartTube F o (z₂, 0) ∈ range (chartTube F' o') := h₂.apply_eq ▸ mem_range_self _
  have hT := det_transition_mul_pos hF hF' hr₁ hr₂
  have e₁ := det_transition hF hF' h₁
  have e₂ := det_transition hF hF' h₂
  set c := LinearMap.det (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toLinearMap
  have hc : c ≠ 0 := (LinearEquiv.isUnit_det'
    (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toLinearEquiv).ne_zero
  have hpos := mul_pos hT (mul_self_pos.2 hc)
  have he : (C₁.det * C₂.det) * (D₁.det * D₂.det) =
      (fderiv ℝ (tubeCoords F' o' ∘ chartTube F o) (z₁, 0)).det *
        (fderiv ℝ (tubeCoords F' o' ∘ chartTube F o) (z₂, 0)).det * (c * c) := by
    linear_combination (-(C₂.det * D₂.det)) * e₁ -
      (fderiv ℝ (tubeCoords F' o' ∘ chartTube F o) (z₁, 0)).det * c * e₂
  by_contra hle
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hle) hD.le]

end SimplyConnectedFour
