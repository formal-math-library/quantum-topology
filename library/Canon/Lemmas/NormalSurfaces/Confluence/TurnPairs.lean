/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.DualSwitches
import Canon.Lemmas.NormalSurfaces.Confluence.ForkCandidate
import Canon.Lemmas.NormalSurfaces.Pattern.CurveClasses
import Canon.Lemmas.NormalSurfaces.Pattern.NoBigon
import Canon.Lemmas.NormalSurfaces.Pattern.OctagonTurns

/-!
# Turns and short gaps

Two crossings of one curve at neighbouring places of an edge in one face are the ends of a short
gap of the side that lies between them, and of two neighbouring pairs one belongs to each side.
Conversely the ends of a short gap make a turn.

* `NormalSurfaces.State.exists_isGapPair_of_succ`: a turn is a pair at a short gap.
* `NormalSurfaces.State.near_lt_far_of_succ`: the sides alternate along an edge.
* `NormalSurfaces.State.Step.exists_isGapPair`: a step is made at a short gap pair, a turn.
-/

open StateCircles

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N} {φ ψ : Q.Crossing}
  {t : τ} {p q : Fin 4}

/-- A crossing lies on the same edge on both sides. -/
theorem onEdge_crossingDualEquiv_iff :
    (Q.crossingDualEquiv φ).OnEdge p q ↔ φ.OnEdge p q :=
  and_congr_right fun _ => And.comm

/-- A switch after another with none between has the next number. -/
theorem switchesBefore_eq_succ {i j : ℕ} (hi : Q.IsSwitch t p q i) (hij : i < j)
    (h : ∀ l, i < l → l < j → ¬ Q.IsSwitch t p q l) :
    Q.switchesBefore t p q j = Q.switchesBefore t p q i + 1 := by
  classical
  unfold switchesBefore
  induction j, (Nat.succ_le_of_lt hij) using Nat.le_induction with
  | base => rw [Nat.count_succ, if_pos hi]
  | succ j hj ih =>
    rw [Nat.count_succ, if_neg (h j (by omega) (by omega)), add_zero,
      ih (by omega) fun l h₁ h₂ => h l h₁ (by omega)]

/-- A smaller number means an earlier place. -/
theorem Crossing.OnEdge.position_lt (ht : ψ.tetrahedron = φ.tetrahedron)
    (h : φ.switchIndex p q < ψ.switchIndex p q) : φ.position q < ψ.position q := by
  classical
  by_contra e
  unfold Crossing.switchIndex switchesBefore at h
  rw [ht] at h
  exact absurd (Nat.count_monotone (Q.IsSwitch φ.tetrahedron p q) (not_lt.1 e)) (not_le.2 h)

/-- A crossing whose next number follows has no switch before the next one. -/
theorem Crossing.OnEdge.not_isSwitch_of_succ (hφ : φ.OnEdge p q)
    (ht : ψ.tetrahedron = φ.tetrahedron) (hi : ψ.switchIndex p q = φ.switchIndex p q + 1) {l : ℕ}
    (h₁ : φ.position q < l) (h₂ : l < ψ.position q) :
    ¬ Q.IsSwitch φ.tetrahedron p q l := by
  classical
  intro hl
  unfold Crossing.switchIndex switchesBefore at hi
  rw [ht] at hi
  have := Nat.count_strict_mono hφ.isSwitch h₁
  have := Nat.count_strict_mono hl h₂
  omega

/-- Two crossings that enclose only uncoloured points are the ends of a gap. -/
theorem isGapEnds_of_succ (hφ : φ.OnEdge p q) (hψ : ψ.OnEdge p q)
    (ht : ψ.tetrahedron = φ.tetrahedron) (hf : ψ.face = φ.face)
    (hi : ψ.switchIndex p q = φ.switchIndex p q + 1) (hdir : ψ.far.1 q < ψ.near.1 q) :
    Q.IsGap φ.tetrahedron φ.near ψ.near ∧
      Q.IsGapEnds φ.tetrahedron φ.near ψ.near φ ψ := by
  have hlt := Crossing.OnEdge.position_lt (p := p) (q := q) ht (by omega)
  have hj := hφ.step
  have hk := hψ.step
  have hψX : ψ.far ∉ Q.pts φ.tetrahedron := ht ▸ ψ.far_notMem
  have hψY : ψ.near ∈ Q.pts φ.tetrahedron := ht ▸ ψ.near_mem
  unfold Crossing.position at hlt
  have colour : ∀ {z : Point N}, z.OnEdge p q → min (φ.near.1 q) (φ.far.1 q) < z.1 q →
      z.1 q ≤ ψ.far.1 q → z ∉ Q.pts φ.tetrahedron := fun {z} hz h₁ h₂ e =>
    hψX ((mem_iff_of_forall_not_isSwitch hφ.1 h₂ (ψ.far.le_succ q)
      (fun l l₁ l₂ => hφ.not_isSwitch_of_succ ht hi (by unfold Crossing.position; omega)
        (by unfold Crossing.position; omega)) hz hψ.2.2 rfl rfl).1 e)
  -- the upper point of the first crossing is uncoloured
  have hup : φ.near.1 q < φ.far.1 q := by
    rcases hj with e | e
    · exact absurd φ.near_mem (colour hφ.2.1 (by omega) (by omega))
    · omega
  have hlo : φ.near.1 q < ψ.near.1 q := by omega
  have hbt : ∀ {z : Point N}, Point.StrictBetween φ.near z ψ.near ↔
      z.OnEdge p q ∧ φ.near.1 q < z.1 q ∧ z.1 q < ψ.near.1 q := fun {z} =>
    ⟨fun h => h.of_edge hφ.1 (fun c hp hq => ⟨hφ.2.1 c hp hq, hψ.2.1 c hp hq⟩) hlo,
      fun h => ⟨p, q, hφ.1, fun c hp hq => ⟨hφ.2.1 c hp hq, h.1 c hp hq, hψ.2.1 c hp hq⟩, h.2⟩⟩
  refine ⟨⟨φ.near_mem, hψY, ⟨ψ.far, hbt.2 ⟨hψ.2.2, by omega, hdir⟩⟩, fun z hz => ?_⟩,
    ⟨rfl, ht, hf, rfl, rfl, hbt.2 ⟨hφ.2.2, hup, by omega⟩,
      hbt.2 ⟨hψ.2.2, by omega, hdir⟩⟩⟩
  obtain ⟨hz0, hz1, hz2⟩ := hbt.1 hz
  exact colour hz0 (by omega) (by omega)

/-- The colours alternate: between neighbours the upper point of the first has the colour of
the lower point of the second. -/
theorem near_lt_far_of_succ (hφ : φ.OnEdge p q) (hψ : ψ.OnEdge p q)
    (ht : ψ.tetrahedron = φ.tetrahedron) (hf : ψ.face = φ.face)
    (hi : ψ.switchIndex p q = φ.switchIndex p q + 1) (hdir : ψ.far.1 q < ψ.near.1 q) :
    φ.near.1 q < φ.far.1 q := by
  obtain ⟨hg, he⟩ := isGapEnds_of_succ hφ hψ ht hf hi hdir
  have hlt := Crossing.OnEdge.position_lt (p := p) (q := q) ht (by omega)
  have h₁ := hφ.step
  have h₂ := he.far_left.of_edge hφ.1
    (fun c hp hq => ⟨hφ.2.1 c hp hq, hψ.2.1 c hp hq⟩) (by unfold Crossing.position at hlt; omega)
  exact h₂.2.1

/-- **Neighbouring crossings of one curve are a pair at a short gap** of the side between them. -/
theorem exists_isGapPair_of_succ (hφ : φ.OnEdge p q) (hψ : ψ.OnEdge p q)
    (ht : ψ.tetrahedron = φ.tetrahedron) (hf : ψ.face = φ.face)
    (hi : ψ.switchIndex p q = φ.switchIndex p q + 1)
    (hc : circleSetoid Q.endPerm Q.sidePerm φ ψ) :
    (ψ.far.1 q < ψ.near.1 q → ∃ A, Q.IsGapPair φ ψ A ∧ Q.ShortFill A) ∧
      (ψ.near.1 q < ψ.far.1 q → ∃ A, Q.IsGapPair φ ψ A ∧ Q.dual.ShortFill A.dual) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hg, he⟩ := isGapEnds_of_succ hφ hψ ht hf hi h
    exact ⟨_, ⟨_, _, _, .inl ⟨hg, he, rfl⟩⟩, _, _, _, ⟨hg, (conn_of_sameCurve hc).2.1⟩, rfl⟩
  · obtain ⟨hg, he⟩ := isGapEnds_of_succ (Q := Q.dual) (φ := Q.crossingDualEquiv φ)
      (ψ := Q.crossingDualEquiv ψ) (onEdge_crossingDualEquiv_iff.2 hφ)
      (onEdge_crossingDualEquiv_iff.2 hψ) ht hf
      (by rw [switchIndex_crossingDualEquiv, switchIndex_crossingDualEquiv, hi]) h
    exact ⟨_, ⟨_, _, _, .inr ⟨hg, he, dual_dual _⟩⟩, _, _, _,
      ⟨hg, (conn_of_sameCurve hc).2.2⟩, dual_dual _⟩

/-- The ends of a gap are neighbours on an edge. -/
theorem IsGapEnds.exists_edge {x y : Point N} (he : Q.IsGapEnds t x y φ ψ) (hg : Q.IsGap t x y) :
    ∃ p q, φ.OnEdge p q ∧ ψ.OnEdge p q ∧ ψ.switchIndex p q = φ.switchIndex p q + 1 := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id he.far_left
  obtain ⟨hf0, hf1, hf2⟩ := he.far_right.of_edge hab
    (fun c ha hb => ⟨(h0 c ha hb).1, (h0 c ha hb).2.2⟩) (by omega)
  have hφ : φ.OnEdge a b := ⟨hab, fun c ha hb => he.near_left ▸ (h0 c ha hb).1,
    fun c ha hb => (h0 c ha hb).2.1⟩
  have hψ : ψ.OnEdge a b := ⟨hab, fun c ha hb => he.near_right ▸ (h0 c ha hb).2.2, hf0⟩
  have hj := hφ.step
  have hk := hψ.step
  rw [he.near_left] at hj
  rw [he.near_right] at hk
  have pφ : φ.position b = x.1 b := by
    unfold Crossing.position
    rw [he.near_left]
    omega
  have pψ : ψ.position b + 1 = y.1 b := by
    unfold Crossing.position
    rw [he.near_right]
    omega
  have hbt : ∀ {z : Point N}, z.OnEdge a b → x.1 b < z.1 b → z.1 b < y.1 b → z ∉ Q.pts t :=
    fun {z} hz h₁ h₂ => hg.notMem_of_between z
      ⟨a, b, hab, fun c ha hb => ⟨(h0 c ha hb).1, hz c ha hb, (h0 c ha hb).2.2⟩, h₁, h₂⟩
  refine ⟨a, b, hφ, hψ, ?_⟩
  have hsw := hφ.isSwitch
  rw [pφ, he.tetrahedron_left] at hsw
  unfold Crossing.switchIndex
  rw [he.tetrahedron_left, he.tetrahedron_right, pφ]
  refine switchesBefore_eq_succ hsw (by omega) fun l h₁ h₂ => ?_
  rintro ⟨u, v, hu, hv, hul, hvl, hne⟩
  exact hne (iff_of_false (hbt hu (by omega) (by omega)) (hbt hv (by omega) (by omega)))

/-- **A step is made at a short gap pair, and that pair is a turn.** -/
theorem Step.exists_isGapPair {A : State g N} (h : Q.Step A) :
    ∃ φ ψ, Q.IsGapPair φ ψ A ∧ Q.IsTurn φ ψ := by
  have key : ∀ {Q : State g N} {t : τ} {x y : Point N}, Q.IsShort t x y →
      ∃ φ ψ, Q.IsGapEnds t x y φ ψ ∧ Q.IsTurn φ ψ := by
    intro Q t x y h
    obtain ⟨z, a, b, hab, h0, h1, h2⟩ := h.1.exists_between
    obtain ⟨s, hsa, hsb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
    obtain ⟨φ, ψ, he, -⟩ := h.1.exists_gapEnds (h0 s hsa hsb).1 (h0 s hsa hsb).2.2
    exact ⟨φ, ψ, he, he.sameCurve h, he.exists_edge h.1⟩
  rcases h with ⟨t, x, y, h, hA⟩ | ⟨t, x, y, h, hA⟩
  · obtain ⟨φ, ψ, he, hturn⟩ := key h
    exact ⟨φ, ψ, ⟨t, x, y, .inl ⟨h.1, he, hA⟩⟩, hturn⟩
  · obtain ⟨φ, ψ, he, hc, p, q, hφ, hψ, hi⟩ := key h
    obtain ⟨φ, rfl⟩ := Q.crossingDualEquiv.surjective φ
    obtain ⟨ψ, rfl⟩ := Q.crossingDualEquiv.surjective ψ
    rw [switchIndex_crossingDualEquiv, switchIndex_crossingDualEquiv] at hi
    refine ⟨φ, ψ, ⟨t, x, y, .inr ⟨h.1, he, hA⟩⟩, ?_, p, q, onEdge_crossingDualEquiv_iff.1 hφ,
      onEdge_crossingDualEquiv_iff.1 hψ, hi⟩
    obtain ⟨ht, hn, hf⟩ := conn_of_sameCurve hc
    rw [dual_dual] at hf
    exact sameCurve_iff.2 ⟨ht, hf, hn⟩

/-- A turn may be seen with both crossings in a given face at the edge. -/
theorem Crossing.OnEdge.exists_inFace (hψ : ψ.OnEdge p q) {a : Fin 4} (hp : a ≠ p) (hq : a ≠ q) :
    ∃ χ : Q.Crossing, χ.tetrahedron = ψ.tetrahedron ∧ χ.face = a ∧ χ.OnEdge p q ∧
      χ.switchIndex p q = ψ.switchIndex p q ∧ circleSetoid Q.endPerm Q.sidePerm ψ χ := by
  obtain ⟨χ, ht, hf, hχ, hi⟩ := Q.exists_crossing ψ.tetrahedron hψ.1 hp hq hψ.switchIndex_lt
  exact ⟨χ, ht, hf, hχ, hi, hψ.sameCurve hχ ht hi.symm⟩

end NormalSurfaces.State
