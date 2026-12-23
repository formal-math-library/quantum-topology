/-
A bounded power of a stretch map carries every crossing over every window.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Covering
import Canon.Lemmas.StandardForms.CurveGraph.Growth

/-!
# Windows are covered

Between the outer parameters of a window of four crossings lie three marked points, so by the
window theorem it shadows the image of every crossing under the window power.

* `StandardForms.CurveGraph.coversWindows`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ}

omit [MulAction G X] in
/-- A power of a homeomorphism is the iterate of the map. -/
theorem homeomorph_pow_apply (x : X) : ∀ k : ℕ, (Φ ^ k) x = (Φ : X → X)^[k] x
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', Function.iterate_succ_apply', ← homeomorph_pow_apply x k]
    rfl

/-- An open interval around two points of an open interval stays in it. -/
theorem exists_Ioo_subset {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J) {y y' : ℝ}
    (hy : y ∈ J) (hy' : y' ∈ J) :
    ∃ yb yt, yb < min y y' ∧ max y y' < yt ∧ Ioo yb yt ⊆ J := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hJ _
    (show min y y' ∈ J by rcases min_choice y y' with h | h <;> rw [h] <;> assumption)
  obtain ⟨δ', hδ', hball'⟩ := Metric.isOpen_iff.1 hJ _
    (show max y y' ∈ J by rcases max_choice y y' with h | h <;> rw [h] <;> assumption)
  refine ⟨min y y' - δ / 2, max y y' + δ' / 2, by linarith, by linarith,
    Ioo_subset_Icc_self.trans (hJc.ordConnected.out (hball ?_) (hball' ?_))⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ')]
    exact half_lt_self hδ'

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty D.Special]
  {κ κ' : Type*} [Finite κ] [Finite κ'] {rp : κ → ℝ → X} {w : κ' → ℝ → X}

/-- **The window power, and every larger one, covers the windows.** -/
theorem coversWindows (P : D.IsIrreducible) (hr : IsProngBasis D rp)
    (hw : IsProngBasis D.rotate w) (hc : 1 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) {N : ℕ}
    (hN : windowPower (Nat.card κ) (Nat.card κ') ≤ N) : CoversWindows D Φ c N := by
  intro l p h u₁ u₂ hl hp hwin hu hm₁ hm₂ hno bn bp hbn hbp
  have hcN : 0 < c ^ N := pow_pos (one_pos.trans hc) N
  have h01 : h 0 < h 1 := (hwin.2 0).1
  have h12 : h 1 < h 2 := (hwin.2 1).1
  have h23 : h 2 < h 3 := (hwin.2 2).1
  have h34 : h 3 < h 4 := (hwin.2 3).1
  set A := (h 0 + bn) / 2 with hA'
  set B := (bp + h 4) / 2 with hB'
  have hA : h 0 < A ∧ A < bn := ⟨by linarith [hbn.1], by linarith [hbn.1]⟩
  have hB : bp < B ∧ B < h 4 := ⟨by linarith [hbp.2], by linarith [hbp.2]⟩
  have hbb : bn < bp := by linarith [hbn.2, hbp.1]
  have hsub : {x ∈ Icc A B | p x ∈ marked D} ⊆
      (({h 1, h 2, h 3} : Finset ℝ) : Set ℝ) := by
    rintro x ⟨hx, hxm⟩
    have hgap : ∀ i : Fin 4, ¬ x ∈ Ioo (h i.castSucc) (h i.succ) := fun i hxi =>
      (hwin.2 i).2 x hxi hxm
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    by_contra! hne
    rcases lt_trichotomy x (h 1) with h' | h' | h'
    · exact hgap 0 ⟨show h 0 < x by linarith [hx.1, hA.1], show x < h 1 from h'⟩
    · exact hne.1 h'
    rcases lt_trichotomy x (h 2) with g' | g' | g'
    · exact hgap 1 ⟨show h 1 < x from h', show x < h 2 from g'⟩
    · exact hne.2.1 g'
    rcases lt_trichotomy x (h 3) with k' | k' | k'
    · exact hgap 2 ⟨show h 2 < x from g', show x < h 3 from k'⟩
    · exact hne.2.2 k'
    · exact hgap 3 ⟨show h 3 < x from k', show x < h 4 by linarith [hx.2, hB.2]⟩
  have hcount : {x ∈ Icc A B | p x ∈ marked D}.ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
      ((Set.ncard_coe_finset _).trans_le Finset.card_le_three)
  have hcross : Linked D (fun x => l (x + u₁)) (fun x => l (x + u₁)) (u₂ - u₁) :=
    linked_of_segment P hr hw (sub_pos.2 hu) (hl.comp_add_const u₁ (mapsTo_univ _ _))
      (by simpa using hm₁) (by simpa using hm₂) (notMem_shortSet_of_leaf hl _)
      (notMem_shortSet_of_leaf hl _) fun x hx => hno _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨F, J, hJ, hJc, hF, ⟨y, hy, hyp⟩, y', hy', δ, σ, e, hg⟩ :=
    shadows_window P hr hw hc hΦ hΦ' hp (show A < B by linarith) hcount hcross hN
  obtain ⟨yb, yt, hyb, hyt, hyJ⟩ := exists_Ioo_subset hJ hJc hy hy'
  have ez : ∀ x v : ℝ, (x : ℂ) + v * I + ⟨0, y⟩ = ⟨x, v + y⟩ := fun x v =>
    Complex.ext (by simp) (by simp)
  refine ⟨fun z => F (z + ⟨0, y⟩), A, B, yb - y, yt - y, y' - y, δ⁻¹, hA.2, hB.1,
    by linarith [min_le_left y y'], by linarith [le_max_left y y'], ?_, fun x hx => ?_,
    ⟨by linarith [min_le_right y y'], by linarith [le_max_right y y']⟩, fun x hx => ?_⟩
  · simpa using hF.comp_affine 1 (⟨0, y⟩ : ℂ) (U := Ioo A B ×ℂ Ioo (yb - y) (yt - y)) fun z hz =>
      ⟨by simpa using Ioo_subset_Icc_self hz.1,
        hyJ ⟨by simp; linarith [hz.2.1], by simp; linarith [hz.2.2]⟩⟩
  · show F _ = _
    rw [show (x : ℂ) + ⟨0, y⟩ = ⟨x, y⟩ from Complex.ext (by simp) (by simp)]
    exact hyp x (Ioo_subset_Icc_self hx)
  · have hxI : x ∈ Icc A B := ⟨by linarith [hx.1, hA.2], by linarith [hx.2, hB.1]⟩
    refine ⟨((σ : ℤ) : ℝ) * x + e + c ^ N * u₁, ?_, ?_⟩
    · have hIA := (hg A ⟨le_rfl, by linarith⟩).1
      have hIB := (hg B ⟨by linarith, le_rfl⟩).1
      have e2 : c ^ N * (u₂ - u₁) = c ^ N * u₂ - c ^ N * u₁ := mul_sub _ _ _
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, neg_mul, one_mul]
          at hIA hIB ⊢
      · exact ⟨by linarith [hx.1, hA.2, hIA.1], by linarith [hx.2, hB.1, hIB.2]⟩
      · exact ⟨by linarith [hx.2, hB.1, hIB.1], by linarith [hx.1, hA.2, hIA.2]⟩
    · simp only [ez, sub_add_cancel, (hg x hxI).2, inv_smul_smul, stretched,
        homeomorph_pow_apply, add_div, mul_div_cancel_left₀ _ hcN.ne']

end StandardForms.CurveGraph
