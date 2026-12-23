/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CrossingWord
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation

/-!
# Paths through the same triangles are homotopic

Two paths of a glued space of ideal triangles which are cut into the same sequence of pieces in
the triangles, with the same sides crossed and the same ends, are homotopic relative to the
ends: the triangle is convex and the gluing of two sides is affine, so the segments between
corresponding points fit together.

## Main statements

* `Surface.IdealRealization.IsCrossingChain.homotopicRel`: the homotopy.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The coordinates of two glued points on the two sides of an edge are exchanged. -/
theorem coord_of_mk_eq_mk (hs : SideLeTwo side) {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (h : mk side f x = mk side g y) :
    (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) ∧
      (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k := by
  rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, rfl⟩ | ⟨k', l', -, -, hxk, hyl, h1, h2⟩
  · exact absurd (by rw [side_unique x.2 hx hy]) hne
  · obtain rfl : k = k' := side_unique x.2 hx hxk
    obtain rfl : l = l' := side_unique y.2 hy hyl
    exact ⟨h1, h2⟩

namespace IsCrossingChain

variable {γ γ' : ℝ → IdealRealization side} {n : ℕ} {t t' : ℕ → ℝ} {f : ℕ → F} {k : ℕ → Fin 3}
  {x x' : ℕ → ℝ → idealTriangle}

/-- A chain with increasing times starts before and ends after any of its inner times. -/
theorem time_strict (hlt : ∀ i ≤ n, t i < t (i + 1)) {i j : ℕ} (hij : i < j) (hj : j ≤ n + 1) :
    t i < t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hij) with rfl | h
    · exact hlt _ (by omega)
    · exact (ih h (by omega)).trans (hlt j (by omega))

/-- **Paths through the same triangles are homotopic.**  Two paths with chains of the same
triangles and crossed sides, with increasing times, and with the same first and last points in
the triangles, are homotopic relative to the ends. -/
theorem homotopicRel (hs : SideLeTwo side) (h : IsCrossingChain side γ n t f k x)
    (h' : IsCrossingChain side γ' n t' f k x') (hlt : ∀ i ≤ n, t i < t (i + 1))
    (hlt' : ∀ i ≤ n, t' i < t' (i + 1)) (hfirst : x' 0 0 = x 0 0) (hlast : x' n 1 = x n 1)
    {c c' : C(I, IdealRealization side)} (hc : ∀ s : I, c s = γ s) (hc' : ∀ s : I, c' s = γ' s) :
    c.HomotopicRel c' {0, 1} := by
  classical
  -- the moving times and the position in a piece
  set T : ℕ → ℝ → ℝ := fun i u => (1 - u) * t i + u * t' i with hT
  have hTlt : ∀ i ≤ n, ∀ u ∈ Icc (0 : ℝ) 1, T i u < T (i + 1) u := by
    intro i hi u hu
    simp only [hT]
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using hlt i hi
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hlt i hi).le (by linarith [hu.2]))
        (mul_lt_mul_of_pos_left (hlt' i hi) hu0)
  set C : ℕ → Set (I × I) := fun i => {p | T i p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ T (i + 1) p.1} with hC
  set lam : ℕ → I × I → ℝ := fun i p => (p.2 - T i p.1) / (T (i + 1) p.1 - T i p.1) with hlam
  have hlam01 : ∀ i ≤ n, ∀ p ∈ C i, lam i p ∈ Icc (0 : ℝ) 1 := by
    intro i hi p hp
    have h1 := hTlt i hi p.1 p.1.2
    exact ⟨div_nonneg (by linarith [hp.1]) (by linarith), (div_le_one (by linarith)).2
      (by linarith [hp.2])⟩
  -- the straight homotopy in a triangle
  set Y : ℕ → I × I → Fin 3 → ℝ := fun i p =>
    (1 - (p.1 : ℝ)) • (x i (t i + lam i p * (t (i + 1) - t i)) : Fin 3 → ℝ) +
      (p.1 : ℝ) • (x' i (t' i + lam i p * (t' (i + 1) - t' i)) : Fin 3 → ℝ) with hY
  have hYmem : ∀ i p, Y i p ∈ idealTriangle := fun i p =>
    convex_idealTriangle (x i _).2 (x' i _).2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  set G : ℕ → I × I → IdealRealization side :=
    fun i p => IdealRealization.mk side (f i) ⟨Y i p, hYmem i p⟩
  have hGc : ∀ i ≤ n, ContinuousOn (G i) (C i) := by
    intro i hi
    have hl : ContinuousOn (lam i) (C i) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p _ => ?_
      have := hTlt i hi p.1 p.1.2
      intro h0
      linarith
    have hmem : ∀ {a b : ℝ}, a ≤ b → MapsTo (fun p => a + lam i p * (b - a)) (C i) (Icc a b) := by
      intro a b hab p hp
      obtain ⟨h0, h1⟩ := hlam01 i hi p hp
      exact ⟨by nlinarith, by nlinarith⟩
    have hx1 : ContinuousOn (fun p => (x i (t i + lam i p * (t (i + 1) - t i)) : Fin 3 → ℝ))
        (C i) :=
      continuous_subtype_val.comp_continuousOn ((h.continuousOn i hi).comp
        (continuousOn_const.add (hl.mul continuousOn_const)) (hmem (h.le i hi)))
    have hx2 : ContinuousOn (fun p => (x' i (t' i + lam i p * (t' (i + 1) - t' i)) : Fin 3 → ℝ))
        (C i) :=
      continuous_subtype_val.comp_continuousOn ((h'.continuousOn i hi).comp
        (continuousOn_const.add (hl.mul continuousOn_const)) (hmem (h'.le i hi)))
    have hu : Continuous fun p : I × I => (p.1 : ℝ) := by fun_prop
    have hYc : ContinuousOn (Y i) (C i) :=
      ((continuous_const.sub hu).continuousOn.smul hx1).add (hu.continuousOn.smul hx2)
    exact (IdealRealization.continuous_mk side (f i)).comp_continuousOn
      (f := fun p => (⟨Y i p, hYmem i p⟩ : idealTriangle))
      (Topology.IsInducing.subtypeVal.continuousOn_iff.2 hYc)
  -- the pieces fit together
  have hTmono : ∀ i j, i < j → j ≤ n + 1 → ∀ p : I × I, T i p.1 < T j p.1 := by
    intro i j hij hj p
    exact time_strict (t := fun i => T i p.1) (fun i hi => hTlt i hi _ p.1.2) hij hj
  have hagree : ∀ i j, i ≤ n → j ≤ n → ∀ p, p ∈ C i → p ∈ C j → G i p = G j p := by
    have key : ∀ i, i + 1 ≤ n → ∀ p, p ∈ C i → p ∈ C (i + 1) → G i p = G (i + 1) p := by
      intro i hi p hp hp'
      have he : (p.2 : ℝ) = T (i + 1) p.1 := le_antisymm hp.2 hp'.1
      have h1 : lam i p = 1 := by
        simp only [hlam, he]
        exact div_self (by linarith [hTlt i (by omega) p.1 p.1.2])
      have h2 : lam (i + 1) p = 0 := by simp [hlam, he]
      have e1 := coord_of_mk_eq_mk hs
        (partner_spec (h.not_isBoundarySide i (by omega))).1.symm (h.exit_eq i (by omega))
        (h.enter_eq i (by omega))
        (((h.eq_mk i (by omega) _ ⟨h.le i (by omega), le_rfl⟩).symm.trans
          (h.eq_mk (i + 1) hi _ ⟨le_rfl, h.le (i + 1) hi⟩)).trans
            (congrArg (fun g => IdealRealization.mk side g _) (h.face_eq i (by omega)).symm))
      have e2 := coord_of_mk_eq_mk hs
        (partner_spec (h.not_isBoundarySide i (by omega))).1.symm (h'.exit_eq i (by omega))
        (h'.enter_eq i (by omega))
        (((h'.eq_mk i (by omega) _ ⟨h'.le i (by omega), le_rfl⟩).symm.trans
          (h'.eq_mk (i + 1) hi _ ⟨le_rfl, h'.le (i + 1) hi⟩)).trans
            (congrArg (fun g => IdealRealization.mk side g _) (h.face_eq i (by omega)).symm))
      set q := partner side (f i) (k i) with hq
      refine Quot.sound ⟨k i, q.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← h.face_eq i (by omega)]
        exact (partner_spec (h.not_isBoundarySide i (by omega))).1.symm
      · rw [← h.face_eq i (by omega)]
        exact (partner_spec (h.not_isBoundarySide i (by omega))).2.symm
      · simp only [hY, h1, one_mul, add_sub_cancel, Pi.add_apply, Pi.smul_apply,
          h.exit_eq i (by omega), h'.exit_eq i (by omega), smul_zero, add_zero]
      · simp only [hY, h2, zero_mul, add_zero, Pi.add_apply, Pi.smul_apply, hq,
          h.enter_eq i (by omega), h'.enter_eq i (by omega), smul_zero]
      · simp only [hY, h1, h2, one_mul, zero_mul, add_zero, add_sub_cancel, Pi.add_apply,
          Pi.smul_apply]
        exact congrArg₂ (fun a b : ℝ => (1 - (p.1 : ℝ)) • a + (p.1 : ℝ) • b) e1.1 e2.1
      · simp only [hY, h1, h2, one_mul, zero_mul, add_zero, add_sub_cancel, Pi.add_apply,
          Pi.smul_apply]
        exact congrArg₂ (fun a b : ℝ => (1 - (p.1 : ℝ)) • a + (p.1 : ℝ) • b) e1.2 e2.2
    intro i j hi hj p hp hp'
    rcases lt_trichotomy i j with hlt'' | rfl | hlt''
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt'') with rfl | hgt
      · exact key i hj p hp hp'
      · exact absurd (hp'.1.trans hp.2) (not_le.2 (hTmono (i + 1) j hgt (by omega) p))
    · rfl
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt'') with rfl | hgt
      · exact (key j hi p hp' hp).symm
      · exact absurd (hp.1.trans hp'.2) (not_le.2 (hTmono (j + 1) i hgt (by omega) p))
  have hcover : ∀ p : I × I, ∃ i : Fin (n + 1), p ∈ C i := by
    intro p
    have hex : ∃ i, (p.2 : ℝ) ≤ T (i + 1) p.1 := by
      refine ⟨n, ?_⟩
      simp only [hT, h.finish, h'.finish]
      linarith [p.2.2.2]
    have hle : Nat.find hex ≤ n := Nat.find_le (by
      simp only [hT, h.finish, h'.finish]
      linarith [p.2.2.2])
    refine ⟨⟨Nat.find hex, by omega⟩, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · simp only [h0, hT, h.start, h'.start]
      simpa using p.2.2.1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      show T (Nat.find hex) p.1 ≤ _
      rw [hm]
      exact (not_le.1 (Nat.find_min hex (show m < Nat.find hex by omega))).le
  choose piece hpiece using hcover
  set H : I × I → IdealRealization side := fun p => G (piece p) p with hH
  have hHeq : ∀ i ≤ n, ∀ p ∈ C i, H p = G i p := fun i hi p hp =>
    hagree _ _ (Fin.is_le _) hi p (hpiece p) hp
  have hHc : Continuous H := by
    refine (locallyFinite_of_finite fun i : Fin (n + 1) => C i).continuous
      (Set.eq_univ_of_forall fun p => mem_iUnion.2 ⟨piece p, hpiece p⟩)
      (fun i => ?_) fun i => ?_
    · show IsClosed ({p : I × I | T i p.1 ≤ p.2} ∩ {p | (p.2 : ℝ) ≤ T (i + 1) p.1})
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))
    exact (hGc i (Fin.is_le i)).congr fun p hp => hHeq i (Fin.is_le i) p hp
  -- the ends of the homotopy
  have hzero : ∀ s : I, H (0, s) = γ s := by
    intro s
    obtain ⟨ha, hb⟩ := hpiece (0, s)
    simp only [hT, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero] at ha hb
    set i : ℕ := ↑(piece (0, s))
    have hi : i ≤ n := Fin.is_le _
    rw [h.eq_mk i hi _ ⟨ha, hb⟩]
    show IdealRealization.mk side (f i) _ = _
    congr 1
    refine Subtype.ext ?_
    simp only [hY, hlam, hT, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, one_smul,
      zero_smul]
    rw [div_mul_cancel₀ _ (by linarith [hlt i hi]), add_sub_cancel]
  have hone : ∀ s : I, H (1, s) = γ' s := by
    intro s
    obtain ⟨ha, hb⟩ := hpiece (1, s)
    simp only [hT, Icc.coe_one, sub_self, one_mul, zero_mul, zero_add] at ha hb
    set i : ℕ := ↑(piece (1, s))
    have hi : i ≤ n := Fin.is_le _
    rw [h'.eq_mk i hi _ ⟨ha, hb⟩]
    show IdealRealization.mk side (f i) _ = _
    congr 1
    refine Subtype.ext ?_
    simp only [hY, hlam, hT, Icc.coe_one, sub_self, one_mul, zero_mul, zero_add, one_smul,
      zero_smul]
    rw [div_mul_cancel₀ _ (by linarith [hlt' i hi]), add_sub_cancel]
  refine ⟨⟨⟨⟨H, hHc⟩, fun s => (hzero s).trans (hc s).symm,
    fun s => (hone s).trans (hc' s).symm⟩, ?_⟩⟩
  rintro u s (rfl | rfl)
  · have hp : ((u, 0) : I × I) ∈ C 0 := by
      refine ⟨by simp [hT, h.start, h'.start], ?_⟩
      have h1 := hTlt 0 (Nat.zero_le n) u u.2
      simp only [hT, h.start, h'.start, mul_zero, add_zero] at h1 ⊢
      exact h1.le
    show H (u, 0) = c 0
    rw [hHeq 0 (Nat.zero_le n) _ hp, hc, Icc.coe_zero,
      h.eq_mk 0 (Nat.zero_le n) 0 ⟨h.start.le, (h.time_mem (i := 0 + 1) (by omega)).1⟩]
    show IdealRealization.mk side (f 0) _ = _
    congr 1
    refine Subtype.ext ?_
    simp only [hY, hlam, hT, h.start, h'.start, Icc.coe_zero, mul_zero, add_zero, sub_zero,
      zero_div, zero_mul, hfirst]
    rw [← add_smul, sub_add_cancel, one_smul]
  · have hp : ((u, 1) : I × I) ∈ C n := by
      refine ⟨?_, by simp [hT, h.finish, h'.finish]⟩
      have h1 := hTlt n le_rfl u u.2
      simp only [hT, h.finish, h'.finish, mul_one] at h1 ⊢
      rw [Icc.coe_one]
      linarith
    show H (u, 1) = c 1
    rw [hHeq n le_rfl _ hp, hc, Icc.coe_one,
      h.eq_mk n le_rfl 1 ⟨(h.time_mem (i := n) (by omega)).2, h.finish.ge⟩]
    show IdealRealization.mk side (f n) _ = _
    congr 1
    refine Subtype.ext ?_
    have h1 : lam n (u, 1) = 1 := by
      have h2 := hTlt n le_rfl u u.2
      simp only [hlam, hT, h.finish, h'.finish, mul_one, Icc.coe_one] at h2 ⊢
      rw [sub_add_cancel] at h2 ⊢
      exact div_self (by linarith)
    simp only [hY, h1, one_mul, add_sub_cancel, h.finish, h'.finish, hlast]
    rw [← add_smul, sub_add_cancel, one_smul]

end IsCrossingChain

end Surface.IdealRealization
