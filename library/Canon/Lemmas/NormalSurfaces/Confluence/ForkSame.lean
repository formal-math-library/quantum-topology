/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.EndPair

/-!
# Two fills of one side commute

Two gaps of a state are the same run of uncoloured points or have no point in common.  Filling one
keeps the other a gap, so the two fills commute.

* `NormalSurfaces.gapPoints_symm`, `NormalSurfaces.State.fillGap_symm`: a gap read from its other
  end.
* `NormalSurfaces.State.IsGap.gapPoints_eq_or_disjoint`: two gaps are equal or disjoint.
* `NormalSurfaces.State.IsGap.fill_comm`: the two fills.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- The points of a gap may be read from either end. -/
theorem gapPoints_symm (t : τ) (p r : Point N) : gapPoints g t r p = gapPoints g t p r :=
  funext fun _ => Set.iUnion_congr fun _ =>
    Set.iUnion_congr_Prop ⟨Point.StrictBetween.symm, Point.StrictBetween.symm⟩ fun _ => rfl

namespace State

variable {Q : State g N}

/-- A run that holds one point between the ends of a gap holds all points of the gap. -/
theorem IsGap.gapPoints_subset {t : τ} {p r z : Point N} {P : τ → Set (Point N)}
    (h : Q.IsGap t p r) (hP : Q.IsRunFamily P) (hz : Point.StrictBetween p z r) (hzP : z ∈ P t)
    (s : τ) : gapPoints g t p r s ⊆ P s := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := hz
  have hlt : p.1 b < r.1 b := by omega
  have key : ∀ n, ∀ u v : Point N, (∀ c, c ≠ a → c ≠ b → u.1 c = 0) →
      (∀ c, c ≠ a → c ≠ b → v.1 c = 0) → p.1 b < u.1 b → v.1 b < r.1 b →
      v.1 b = u.1 b + n → (u ∈ P t ↔ v ∈ P t) := by
    intro n
    induction n with
    | zero =>
      intro u v hu hv _ _ e
      rw [Point.eq_of_edge hab hu hv (by omega)]
    | succ n ih =>
      intro u v hu hv hpu hvr e
      obtain ⟨w, hadj, hw, hwb⟩ := Point.exists_adj_of_lt hab hu
        (by have := r.le_succ b; omega)
      have hbetween : ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) → p.1 b < x.1 b →
          x.1 b < r.1 b → x ∉ Q.pts t := fun x hx hx1 hx2 =>
        h.notMem_of_between x ⟨a, b, hab,
          fun c hca hcb => ⟨(h0 c hca hcb).1, hx c hca hcb, (h0 c hca hcb).2.2⟩, hx1, hx2⟩
      rw [← ih w v hw hv (by omega) hvr (by omega)]
      exact ⟨fun hu' => (hP.neighbour t u w hu' hadj).resolve_right
          (hbetween w hw (by omega) (by omega)),
        fun hw' => (hP.neighbour t w u hw' hadj.symm).resolve_right
          (hbetween u hu hpu (by omega))⟩
  intro x hx
  simp only [gapPoints, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨w, hw, hxw⟩ := hx
  refine (hP.glue.mem_iff_of_mem_pointClass hxw).2 ?_
  obtain ⟨hw0, hw1, hw2⟩ :=
    (Point.strictBetween_iff_of_lt hab (fun c hca hcb => ⟨(h0 c hca hcb).1, (h0 c hca hcb).2.2⟩)
      hlt).1 hw
  rcases le_total (z.1 b) (w.1 b) with e | e
  · exact (key _ z w (fun c hca hcb => (h0 c hca hcb).2.1) hw0 h1 hw2
      (Nat.add_sub_cancel' e).symm).1 hzP
  · exact (key _ w z hw0 (fun c hca hcb => (h0 c hca hcb).2.1) hw1 h2
      (Nat.add_sub_cancel' e).symm).2 hzP

/-- **Two gaps are equal or disjoint.** -/
theorem IsGap.gapPoints_eq_or_disjoint {t t' : τ} {p r p' r' : Point N} (h : Q.IsGap t p r)
    (h' : Q.IsGap t' p' r') :
    gapPoints g t p r = gapPoints g t' p' r' ∨
      ∀ s, Disjoint (gapPoints g t p r s) (gapPoints g t' p' r' s) := by
  refine or_iff_not_imp_right.2 fun hne => ?_
  simp only [not_forall, Set.not_disjoint_iff] at hne
  obtain ⟨s, x, hx, hx'⟩ := hne
  have key : ∀ {t t' : τ} {p r p' r' : Point N}, Q.IsGap t p r → Q.IsGap t' p' r' →
      x ∈ gapPoints g t p r s → x ∈ gapPoints g t' p' r' s →
      ∀ s, gapPoints g t p r s ⊆ gapPoints g t' p' r' s := by
    intro t t' p r p' r' h h' hx hx'
    simp only [gapPoints, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨z, hz, hxz⟩ := hx
    exact h.gapPoints_subset h'.isRunFamily hz
      ((h'.isRunFamily.glue.mem_iff_of_mem_pointClass hxz).1 hx')
  exact funext fun s => (key h h' hx hx' s).antisymm (key h' h hx' hx s)

/-- A gap filled from its other end. -/
theorem fillGap_symm (t : τ) (p r : Point N) : Q.fillGap t r p = Q.fillGap t p r := by
  simp only [fillGap, gapPoints_symm t p r]

/-- **Two gaps of one state** are one, or each is a gap after filling the other and the two fills
commute. -/
theorem IsGap.fill_comm {t t' : τ} {p r p' r' : Point N} (h : Q.IsGap t p r)
    (h' : Q.IsGap t' p' r') :
    Q.fillGap t p r = Q.fillGap t' p' r' ∨
      (Q.fillGap t p r).IsGap t' p' r' ∧ (Q.fillGap t' p' r').IsGap t p r ∧
        (Q.fillGap t p r).fillGap t' p' r' = (Q.fillGap t' p' r').fillGap t p r := by
  rcases h.gapPoints_eq_or_disjoint h' with e | hdis
  · exact Or.inl (by simp only [fillGap, e])
  refine Or.inr ⟨⟨(Q.le_fill _).1 _ h'.left_mem, (Q.le_fill _).1 _ h'.right_mem,
      h'.exists_between, fun z hz e => ?_⟩, ⟨(Q.le_fill _).1 _ h.left_mem,
      (Q.le_fill _).1 _ h.right_mem, h.exists_between, fun z hz e => ?_⟩,
    fill_fill_congr _ _ _ _ fun s x => by tauto⟩
  · exact ((Q.mem_fill_pts _).1 e).elim (h'.notMem_of_between z hz) fun e' =>
      Set.disjoint_left.1 (hdis t') e' (IsGap.mem_gapPoints hz)
  · exact ((Q.mem_fill_pts _).1 e).elim (h.notMem_of_between z hz) fun e' =>
      Set.disjoint_left.1 (hdis t) (IsGap.mem_gapPoints hz) e'

end State

end NormalSurfaces
