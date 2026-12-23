import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SurfaceAgreement
import Canon.Other.Proofs.Knot.Diagram.PicturePiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedPoints

/-!
# Numbered ends carried along the rim

Two numberings of the points of a surface over a circle of the plane at two times correspond when
each point moves continuously over the circle along the surface from the one to the other.

## Main definitions

* `LinkCobordism.IsRimMotion`.

## Main results

* `LinkCobordism.isRimMotion_refl`, `LinkCobordism.IsRimMotion.trans`;
* `LinkCobordism.ColumnMotion.isRimMotion_of_keeps`, `LinkCobordism.IsRimMotion.congr`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁) {c : ℝ × ℝ} {r s t u : ℝ} {n : ℕ}
  {e e' e'' : Fin n → PictureEnd}

/-- Each end of `e` at the time `s` goes to the same of `e'` at `t` by a path in the surface over
the rim that goes forward in time, with the same direction. -/
def IsRimMotion (c : ℝ × ℝ) (r s t : ℝ) (e e' : Fin n → PictureEnd) : Prop :=
  ∀ j, (e j).2 = (e' j).2 ∧ ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn ξ (Icc s t) ∧
    ξ s = (e j).1 ∧ ξ t = (e' j).1 ∧ ∀ τ ∈ Icc s t,
      (ξ τ, τ) ∈ T.carrier ∧ (ξ τ 0 - c.1) ^ 2 + (ξ τ 1 - c.2) ^ 2 = r ^ 2

variable {T}

/-- At one time the ends stay. -/
theorem isRimMotion_refl (h : ∀ j, ((e j).1, s) ∈ T.carrier ∧
    ((e j).1 0 - c.1) ^ 2 + ((e j).1 1 - c.2) ^ 2 = r ^ 2) : T.IsRimMotion c r s s e e :=
  fun j => ⟨rfl, fun _ => (e j).1, continuousOn_const, rfl, rfl, fun τ hτ => by
    rw [le_antisymm hτ.2 hτ.1]; exact h j⟩

/-- Motions of the ends compose. -/
theorem IsRimMotion.trans (h : T.IsRimMotion c r s t e e') (h' : T.IsRimMotion c r t u e' e'')
    (hst : s ≤ t) (htu : t ≤ u) : T.IsRimMotion c r s u e e'' := fun j => by
  classical
  obtain ⟨hd, ξ, hξ, hξs, hξt, hξm⟩ := h j
  obtain ⟨hd', η, hη, hηt, hηu, hηm⟩ := h' j
  have hl : EqOn (fun τ => if τ ≤ t then ξ τ else η τ) ξ (Icc s t) := fun τ hτ => if_pos hτ.2
  have hr : EqOn (fun τ => if τ ≤ t then ξ τ else η τ) η (Icc t u) := fun τ hτ => by
    rcases hτ.1.eq_or_lt with rfl | hlt
    · simp [hξt, hηt]
    · simp [hlt.not_ge]
  refine ⟨hd.trans hd', fun τ => if τ ≤ t then ξ τ else η τ, ?_, ?_, ?_, fun τ hτ => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hst htu]
    exact (hξ.congr hl).union_of_isClosed (hη.congr hr) isClosed_Icc isClosed_Icc
  · exact (hl (left_mem_Icc.2 hst)).trans hξs
  · exact (hr (right_mem_Icc.2 htu)).trans hηu
  · rcases le_total τ t with hle | hle
    · simpa only [hl ⟨hτ.1, hle⟩] using hξm τ ⟨hτ.1, hle⟩
    · simpa only [hr ⟨hle, hτ.2⟩] using hηm τ ⟨hle, hτ.2⟩

/-- A motion that keeps a circle outside the open disc of its column carries the numbered ends
over it along the surface. -/
theorem ColumnMotion.isRimMotion_of_keeps {L : Link} {x c₀ : ℝ × ℝ} {r' ρ : ℝ}
    (M : T.ColumnMotion x r' c₀ ρ s t) (hL : T.IsSliceAt s L) (hst : s ≤ t)
    (hkeep : ∀ u y, ((M.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      ((M.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r))
    (he : L.IsRimList c r e) (hout : ∀ j, ((e j).1 0, (e j).1 1) ∉ openRoundDisc x r') :
    T.IsRimMotion c r s t e fun j => Prod.map M.spaceMap id (e j) := fun j => by
  refine ⟨rfl, fun τ => M.spaceAt τ (e j).1, (M.continuous_spaceAt _).continuousOn,
    congrFun M.spaceAt_start _, rfl, fun τ hτ => ?_⟩
  obtain ⟨i, u, hu, -⟩ := he.1 j
  obtain ⟨hmem, -⟩ := M.spaceAt_mem hL hst (hu ▸ mem_iUnion.2 ⟨i, u, rfl⟩) (hout j) hτ
  have hon : ((M.spaceAt τ (e j).1 0, M.spaceAt τ (e j).1 1) : ℝ × ℝ) ∈
      roundDisc c r \ openRoundDisc c r := by
    rw [M.spaceAt_shadow]
    exact ⟨(hkeep _ (_, s)).2.2 (he.mem_roundDisc j),
      fun h => he.notMem_openRoundDisc j ((hkeep _ (_, s)).1.1 h)⟩
  exact ⟨hmem, le_antisymm hon.1 (not_lt.1 hon.2)⟩

/-- Surfaces that agree outside the open disc carry the ends over the rim alike. -/
theorem IsRimMotion.congr {K₀ K₁ : Link} {T' : LinkCobordism K₀ K₁}
    (h : T.IsRimMotion c r s t e e') (hag : AgreeOff T T' c r (Icc s t)) :
    T'.IsRimMotion c r s t e e' := fun j => by
  obtain ⟨hd, ξ, hξ, hs, ht, hm⟩ := h j
  exact ⟨hd, ξ, hξ, hs, ht, fun τ hτ => ⟨(hag.mem_carrier_iff (p := (ξ τ, τ)) hτ
    fun hlt => (show _ < _ from hlt).ne (hm τ hτ).2).1 (hm τ hτ).1, (hm τ hτ).2⟩⟩

end Canon.LinkCobordism

end
