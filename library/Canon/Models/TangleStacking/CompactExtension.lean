import Canon.Models.TangleStacking.TransitionSmall
import Canon.Models.TangleStacking.CutOffPiece
import Canon.Models.TangleStacking.ChainPieces

open Set

noncomputable section

namespace TangleStacking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The move of an isotopy fixes every point that the isotopy fixes at every time. -/
theorem transition_of_fixed {φ χ : ℝ × E → E} (hχ : ∀ t p, χ (t, φ (t, p)) = p) {P : Set E}
    (hP : ∀ t, ∀ p ∈ P, φ (t, p) = p) (a b : ℝ) {x : E} (hx : x ∈ P) :
    transition φ χ (a, b, x) = x := by
  have h : χ (a, x) = x := by
    have := hχ a x
    rwa [hP a x hx] at this
  simp only [transition, h]
  exact hP b x hx

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- An isotopy that fixes `P` at every time agrees at time `1`, on a compact set `S`, with an
isotopy that fixes `P` at every time and is the identity outside one compact set at every
time. -/
theorem exists_isotopy_compactSupport {φ : ℝ × E → E}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hinv : SliceInverses φ)
    (h0 : ∀ p, φ (0, p) = p) {P : Set E} (hP : ∀ t, ∀ p ∈ P, φ (t, p) = p) {S : Set E}
    (hS : IsCompact S) :
    ∃ Ψ : ℝ × E → E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ ∧ SliceInverses Ψ ∧
      (∀ p, Ψ (0, p) = p) ∧ (∀ t, ∀ p ∈ P, Ψ (t, p) = p) ∧
      (∃ K : Set E, IsCompact K ∧ ∀ t p, p ∉ K → Ψ (t, p) = p) ∧
      ∀ p ∈ S, Ψ (1, p) = φ (1, p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨χ, hχ, hχ1, hχ2⟩ := exists_smooth_joint_inverse hφ hinv
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (transition φ χ) := contDiff_transition hφ hχ
  have hdiag : ∀ a x, transition φ χ (a, a, x) = x := transition_diag hχ2
  have hC : IsCompact (φ '' (Icc (0 : ℝ) 1 ×ˢ S)) := (isCompact_Icc.prod hS).image hφ.continuous
  obtain ⟨β, hβ, hβ0, hβ1, hβC, hβK, L, hL0, hL⟩ := exists_cutoff hC
  have hη : 0 < min (1 / (4 * (L + 1))) (1 / 4 : ℝ) := lt_min (by positivity) (by norm_num)
  obtain ⟨δ, hδ, hsmall⟩ := exists_uniform_small hF hdiag hβK hη
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNδ : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  let G : ℕ → ℝ × E → E := fun k q =>
    q.2 + β q.2 • (transition φ χ ((k : ℝ) / N, ((k : ℝ) + q.1) / N, q.2) - q.2)
  have hGs : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G k) := fun k =>
    contDiff_snd.add ((hβ.comp contDiff_snd).smul ((hF.comp (contDiff_const.prodMk
      (((contDiff_const.add contDiff_fst).div_const _).prodMk contDiff_snd))).sub contDiff_snd))
  have hG0 : ∀ k x, G k (0, x) = x := fun k x => by simp [G, hdiag]
  have hGP : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ P, G k (s, x) = x := fun k s _ x hx => by
    simp [G, transition_of_fixed hχ1 hP _ _ hx]
  have hGK : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (tsupport β)ᶜ, G k (s, x) = x :=
    fun k s _ x hx => by simp [G, image_eq_zero_of_notMem_tsupport hx]
  have hGinv : ∀ k < N, ∀ s ∈ Icc (0 : ℝ) 1, ∃ ψ : E → E,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ p, ψ (G k (s, p)) = p) ∧
        ∀ p, G k (s, ψ p) = p := by
    intro k hk s hs
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have ha : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hNpos]; linarith⟩
    have hb : ((k : ℝ) + s) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hs.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hNpos.le,
        by rw [div_le_one hNpos]; linarith [hs.2]⟩
    have hab : |((k : ℝ) + s) / N - (k : ℝ) / N| < δ := by
      rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (div_nonneg hs.1 hNpos.le)]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hs.2 hNpos.le) hNδ
    set w : E → E := fun y => transition φ χ ((k : ℝ) / N, ((k : ℝ) + s) / N, y) - y
    have hslice : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => transition φ χ ((k : ℝ) / N, ((k : ℝ) + s) / N, y)) :=
      hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := hslice.sub contDiff_id
    have hw0 : ∀ x ∈ tsupport β, ‖w x‖ ≤ 1 / (4 * (L + 1)) := fun x hx =>
      ((hsmall _ ha _ hb x hx hab).1.trans_le (min_le_left _ _)).le
    have hw1 : ∀ x ∈ tsupport β, ‖fderiv ℝ w x‖ ≤ 1 / 4 := by
      intro x hx
      have hd : DifferentiableAt ℝ
          (fun y => transition φ χ ((k : ℝ) / N, ((k : ℝ) + s) / N, y)) x :=
        (hslice.differentiable (by simp)) x
      have e : fderiv ℝ w x = fderiv ℝ
          (fun y => transition φ χ ((k : ℝ) / N, ((k : ℝ) + s) / N, y)) x -
            ContinuousLinearMap.id ℝ E := by
        exact (hd.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
      rw [e]
      exact ((hsmall _ ha _ hb x hx hab).2.trans_le (min_le_right _ _)).le
    obtain ⟨ψ, hψ, h1, h2⟩ :=
      exists_inverse_cutoff hβ hw hβ0 hβ1 subset_rfl hL0 hL hw0 hw1
    exact ⟨ψ, hψ, h1, h2⟩
  refine ⟨pieceChain G N N, contDiff_pieceChain hGs N, fun t => pieceChain_inverse hGinv N le_rfl t,
    fun p => pieceChain_of_nonpos hG0 N le_rfl p, fun t p hp => pieceChain_of_fixed hGP N t hp,
    ⟨tsupport β, hβK, fun t p hp => pieceChain_of_fixed hGK N t hp⟩, fun p hp => ?_⟩
  set y : ℕ → E := fun j => φ ((j : ℝ) / N, p)
  have hyC : ∀ j ≤ N, β (y j) = 1 := by
    intro j hj
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    exact hβC _ ⟨((j : ℝ) / N, p),
      ⟨⟨by positivity, by rw [div_le_one hNpos]; exact hj'⟩, hp⟩, rfl⟩
  have hy : ∀ j < N, G j (1, y j) = y (j + 1) := by
    intro j hj
    simp only [G, hyC j hj.le, one_smul, add_sub_cancel]
    simp only [y, transition, hχ1]
    push_cast
    rfl
  have h := pieceChain_one hy N le_rfl
  have hy0 : y 0 = p := by simp [y, h0]
  have hyN : y N = φ (1, p) := by simp [y, div_self hNpos.ne']
  rw [hy0, hyN] at h
  exact h

end TangleStacking
