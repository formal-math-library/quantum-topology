import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pieces between two pieces with the same sets

Two pieces with the same sets are the ends of a smooth family of pieces with these sets: height and
suture function go over linearly, the suture function being stretched in between so that its band
stays where all the combinations are transversal.

## Main results

* `Canon.Sutured.Piece.HasSameSets.exists_family`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P Q : Piece N}

/-- A combination with positive weights of two numbers of one sign has this sign. -/
private theorem combination_sign {t k a b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hk : 0 < k)
    (h0 : b = 0 ↔ a = 0) (hp : 0 < b ↔ 0 < a) :
    (k * ((1 - t) * a + t * b) = 0 ↔ a = 0) ∧ (0 < k * ((1 - t) * a + t * b) ↔ 0 < a) := by
  rw [mul_pos_iff_of_pos_left hk, mul_eq_zero_iff_left hk.ne']
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : b < 0 := lt_of_le_of_ne (not_lt.1 fun h => ha.not_gt (hp.1 h))
      fun h => ha.ne (h0.1 h)
    have : (1 - t) * a + t * b < 0 := by
      rcases ht.1.eq_or_lt with rfl | h
      · simpa using ha
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) ha.le]
    exact ⟨iff_of_false this.ne ha.ne, iff_of_false this.not_gt ha.not_gt⟩
  · simp [ha, h0.2 ha]
  · have hb : 0 < b := hp.2 ha
    have : 0 < (1 - t) * a + t * b := by
      rcases ht.1.eq_or_lt with rfl | h
      · simpa using ha
      · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) ha.le]
    exact ⟨iff_of_false this.ne' ha.ne', iff_of_true this ha⟩

/-- The differential of a combination of two functions. -/
private theorem mvfderiv_combination {f g : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (a b : ℝ) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => a * f y + b * g y) x v =
      a * mvfderiv (𝓡 3) f x v + b * mvfderiv (𝓡 3) g x v := by
  have hc : ∀ c : ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun _ : N => c) x := fun _ =>
    mdifferentiableAt_const
  rw [mvfderiv_fun_add (g := fun y => a * f y) (g' := fun y => b * g y) ((hc a).mul hf)
    ((hc b).mul hg), mvfderiv_fun_mul (hc a) hf, mvfderiv_fun_mul (hc b) hg]
  simp [mvfderiv_const]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A smooth family of pieces with the same sets joins any two pieces with the same sets. -/
theorem HasSameSets.exists_family (h : HasSameSets P Q) :
    ∃ R : ℝ → Piece N, R 0 = P ∧ R 1 = Q ∧ (∀ s, HasSameSets P (R s)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × N => (R p.1).height p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (R p.1).sign p.2 := by
  have hh := P.isCompactSide.contMDiff
  have hh' := Q.isCompactSide.contMDiff
  have hs := P.contMDiff_sign
  have hs' := Q.contMDiff_sign
  have hd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y := fun hg y => (hg y).mdifferentiableAt (by simp)
  -- a field that keeps the edge and raises both suture functions at the sutures
  obtain ⟨Y, K, V, hY, hK, hYK, hV, hsV, -, hYV⟩ := exists_field_mfderiv_eq isOpen_univ
    (hh.prodMk_space hs).contMDiffOn P.isCompact_sutures (subset_univ _)
    (fun y hy => P.transverse y hy.1 (by simp [show P.sign y = 0 from hy.2])) ((0 : ℝ), (1 : ℝ))
  have hval : ∀ y ∈ V, mvfderiv (𝓡 3) P.height y (Y y) = 0 ∧
      mvfderiv (𝓡 3) P.sign y (Y y) = 1 := fun y hy =>
    have e := (mfderiv_pair_apply (hd hh y) (hd hs y) (Y y)).symm.trans (hYV y hy)
    ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  set G : Set N := V ∩ {y | 0 < mvfderiv (𝓡 3) Q.sign y (Y y)}
  have hG : IsOpen G := hV.inter (isOpen_lt continuous_const
    (continuousOn_univ.1 (continuousOn_mfderiv_apply isOpen_univ hs'.contMDiffOn hY.contMDiffOn)))
  have hsG : P.sutures ⊆ G := fun y hy => by
    have h0 : Q.sign y = 0 := (h.sign_eq_zero_iff hy.1).2 hy.2
    have hnn : 0 ≤ mvfderiv (𝓡 3) Q.sign y (Y y) :=
      mfderiv_nonneg_of_signs hh hs hs' hY hK hYK hV (hsV hy) hYV
        (fun z hz hz' => ((h.sign_pos_iff (hz.trans hy.1)).2 hz').le) hy.2 h0
    refine ⟨hsV hy, hnn.lt_of_ne' fun he => ?_⟩
    have := h.symm.mfderiv_sign_eq_zero (h.sutures_eq.ge hy)
      (h.mfderiv_height_eq_zero hy.1 (hval y (hsV hy)).1) he
    exact one_ne_zero ((hval y (hsV hy)).2.symm.trans this)
  obtain ⟨m, hm, hmle⟩ : ∃ m > (0 : ℝ), ∀ y ∈ P.edge, y ∉ G →
      m ≤ |P.sign y| ∧ m ≤ |Q.sign y| := by
    rcases (P.edge \ G).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy hy' => absurd (he.le ⟨hy, hy'⟩) (notMem_empty y)⟩
    obtain ⟨z, hz, hmin⟩ := (P.isCompact_edge.diff hG).exists_isMinOn hne
      (hs.continuous.abs.min hs'.continuous.abs).continuousOn
    refine ⟨_, lt_min (abs_pos.2 fun h0 => hz.2 (hsG ⟨hz.1, h0⟩))
      (abs_pos.2 fun h0 => hz.2 (hsG ⟨hz.1, (h.sign_eq_zero_iff hz.1).1 h0⟩)), fun y hy hy' => ?_⟩
    exact le_min_iff.1 (hmin ⟨hy, hy'⟩)
  set c := 2 / m + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (by positivity)
  set T := Real.smoothTransition
  set τ : ℝ → ℝ := fun s => T (3 * s - 1)
  set κ : ℝ → ℝ := fun s => 1 + (c - 1) * (T (3 * s) * T (3 - 3 * s))
  have hτ : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hκ : ∀ s, 1 ≤ κ s := fun s => le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hc)
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)))
  have hcase : ∀ s, τ s = 0 ∨ τ s = 1 ∨ κ s = c := fun s => by
    rcases le_or_gt (3 * s - 1) 0 with h1 | h1
    · exact .inl (Real.smoothTransition.zero_of_nonpos h1)
    rcases le_or_gt 1 (3 * s - 1) with h2 | h2
    · exact .inr (.inl (Real.smoothTransition.one_of_one_le h2))
    refine .inr (.inr ?_)
    simp only [κ, T, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * s),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - 3 * s)]
    ring
  set H : ℝ → N → ℝ := fun s y => (1 - τ s) * P.height y + τ s * Q.height y
  set S : ℝ → N → ℝ := fun s y => κ s * ((1 - τ s) * P.sign y + τ s * Q.sign y)
  have hH : ∀ s y, (H s y = 0 ↔ P.height y = 0) ∧ (0 < H s y ↔ 0 < P.height y) := fun s y => by
    simpa [H] using combination_sign (hτ s) one_pos (h.height_eq_zero_iff y) (h.height_pos_iff y)
  have hS : ∀ s y, P.height y = 0 →
      (S s y = 0 ↔ P.sign y = 0) ∧ (0 < S s y ↔ 0 < P.sign y) := fun s y hy =>
    combination_sign (hτ s) (zero_lt_one.trans_le (hκ s)) (h.sign_eq_zero_iff hy)
      (h.sign_pos_iff hy)
  have hH' : ∀ s y, 0 ≤ H s y ↔ 0 ≤ P.height y := fun s y => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, @eq_comm _ 0 (P.height y), (hH s y).1,
      (hH s y).2]
  have hside : ∀ s, {y | 0 ≤ H s y} = P.side := fun s => Set.ext (hH' s)
  have hsut : ∀ s, {y | H s y = 0 ∧ S s y = 0} = P.sutures := fun s => Set.ext fun y =>
    ⟨fun ⟨h1, h2⟩ => ⟨(hH s y).1.1 h1, (hS s y ((hH s y).1.1 h1)).1.1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨(hH s y).1.2 h1, (hS s y h1).1.2 h2⟩⟩
  have hHm : ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (H s) := fun s =>
    (contMDiff_const.mul hh).add (contMDiff_const.mul hh')
  have hSm : ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S s) := fun s =>
    contMDiff_const.mul ((contMDiff_const.mul hs).add (contMDiff_const.mul hs'))
  have hdH : ∀ s y v, mvfderiv (𝓡 3) (H s) y v =
      (1 - τ s) * mvfderiv (𝓡 3) P.height y v + τ s * mvfderiv (𝓡 3) Q.height y v :=
    fun s y v => mvfderiv_combination (hd hh y) (hd hh' y) _ _ v
  have hdS : ∀ s y v, mvfderiv (𝓡 3) (S s) y v =
      κ s * (1 - τ s) * mvfderiv (𝓡 3) P.sign y v + κ s * τ s * mvfderiv (𝓡 3) Q.sign y v :=
    fun s y v => by
      rw [show S s = fun z => κ s * (1 - τ s) * P.sign z + κ s * τ s * Q.sign z from
        funext fun z => by simp only [S]; ring]
      exact mvfderiv_combination (hd hs y) (hd hs' y) _ _ v
  have hreg : ∀ s y, H s y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H s) y ≠ 0 := fun s y hy h0 => by
    have hy' := (hH s y).1.1 hy
    obtain ⟨v, hv⟩ : ∃ v, 0 < mvfderiv (𝓡 3) P.height y v := by
      by_contra! hle
      refine P.isCompactSide.regular y hy' (ContinuousLinearMap.ext fun v => ?_)
      show mvfderiv (𝓡 3) P.height y v = 0
      refine le_antisymm (hle v) ?_
      have := hle (-v)
      rwa [map_neg, neg_nonpos] at this
    have := hdH s y v
    rw [show mvfderiv (𝓡 3) (H s) y v = 0 from DFunLike.congr_fun h0 v] at this
    rcases (hτ s).1.eq_or_lt with ht | ht
    · rw [← ht] at this; linarith
    · nlinarith [h.mfderiv_height_pos hy' hv, mul_nonneg (sub_nonneg.2 (hτ s).2) hv.le]
  let R : ℝ → Piece N := fun s =>
  { height := H s
    sign := S s
    filled := P.filled
    isCompactSide := ⟨hHm s, hreg s, (hside s).symm ▸ P.isCompact_side⟩
    contMDiff_sign := hSm s
    isConnected := (hside s).symm ▸ P.isConnected
    filled_subset := (hsut s).symm ▸ P.filled_subset
    filled_components := (hsut s).symm ▸ P.filled_components
    transverse := fun y hy hys => by
      have hy' := (hH s y).1.1 hy
      have hk : 0 < κ s := zero_lt_one.trans_le (hκ s)
      by_cases hyG : y ∈ G
      · have hv := hval y hyG.1
        refine surjective_mfderiv_pair (hd (hHm s) y) (hd (hSm s) y) (hreg s y hy) (v := Y y)
          ?_ ?_
        · show mvfderiv (𝓡 3) (H s) y (Y y) = 0
          rw [hdH, hv.1, h.mfderiv_height_eq_zero hy' hv.1]
          ring
        · show mvfderiv (𝓡 3) (S s) y (Y y) ≠ 0
          rw [hdS, hv.2]
          rcases (hτ s).1.eq_or_lt with ht | ht
          · rw [← ht]; simpa using hk.ne'
          · exact (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hk.le
              (sub_nonneg.2 (hτ s).2)) zero_le_one) (mul_pos (mul_pos hk ht) hyG.2)).ne'
      · have hsmall : ∀ {a : ℝ}, |κ s * a| ≤ 1 → |a| ≤ 1 := fun {a} ha => by
          rw [abs_mul, abs_of_pos hk] at ha
          exact (le_mul_of_one_le_left (abs_nonneg a) (hκ s)).trans ha
        rcases hcase s with h1 | h1 | h1
        · obtain ⟨v, hv⟩ := P.transverse y hy'
            (hsmall (by simpa [S, h1] using hys)) ((0 : ℝ), (1 : ℝ))
          have e := (mfderiv_pair_apply (hd hh y) (hd hs y) v).symm.trans hv
          refine surjective_mfderiv_pair (hd (hHm s) y) (hd (hSm s) y) (hreg s y hy) (v := v)
            ?_ ?_
          · show mvfderiv (𝓡 3) (H s) y v = 0
            rw [hdH, h1, show mvfderiv (𝓡 3) P.height y v = 0 from congrArg Prod.fst e]
            ring
          · show mvfderiv (𝓡 3) (S s) y v ≠ 0
            rw [hdS, h1, show mvfderiv (𝓡 3) P.sign y v = 1 from congrArg Prod.snd e]
            simpa using hk.ne'
        · obtain ⟨v, hv⟩ := Q.transverse y ((h.height_eq_zero_iff y).2 hy')
            (hsmall (by simpa [S, h1] using hys)) ((0 : ℝ), (1 : ℝ))
          have e := (mfderiv_pair_apply (hd hh' y) (hd hs' y) v).symm.trans hv
          refine surjective_mfderiv_pair (hd (hHm s) y) (hd (hSm s) y) (hreg s y hy) (v := v)
            ?_ ?_
          · show mvfderiv (𝓡 3) (H s) y v = 0
            rw [hdH, h1, show mvfderiv (𝓡 3) Q.height y v = 0 from congrArg Prod.fst e]
            ring
          · show mvfderiv (𝓡 3) (S s) y v ≠ 0
            rw [hdS, h1, show mvfderiv (𝓡 3) Q.sign y v = 1 from congrArg Prod.snd e]
            simpa using hk.ne'
        · -- in between the band is inside `G`
          exfalso
          obtain ⟨ha, hb⟩ := hmle y hy' hyG
          have hle : m ≤ |(1 - τ s) * P.sign y + τ s * Q.sign y| := by
            rcases lt_trichotomy (P.sign y) 0 with hn | hn | hn
            · have hq : Q.sign y ≤ 0 := not_lt.1 fun hq => hn.not_gt ((h.sign_pos_iff hy').1 hq)
              rw [abs_of_neg hn] at ha
              rw [abs_of_nonpos hq] at hb
              exact le_trans (by nlinarith [(hτ s).1, (hτ s).2]) (neg_le_abs _)
            · rw [hn, abs_zero] at ha; linarith
            · rw [abs_of_pos hn] at ha
              rw [abs_of_pos ((h.sign_pos_iff hy').2 hn)] at hb
              exact le_trans (by nlinarith [(hτ s).1, (hτ s).2]) (le_abs_self _)
          simp only [S, h1, abs_mul, abs_of_pos (zero_lt_one.trans_le hc)] at hys
          have : c * m ≤ 1 :=
            (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hc)).trans hys
          rw [add_mul, div_mul_cancel₀ _ hm.ne'] at this
          linarith }
  have hsame : ∀ s, HasSameSets P (R s) := fun s => by
    refine ⟨hside s, Set.ext fun y => ?_, Set.ext fun y => ?_, rfl⟩
    · show H s y = 0 ∧ 0 ≤ S s y ↔ P.height y = 0 ∧ 0 ≤ P.sign y
      rw [(hH s y).1]
      refine and_congr_right fun hy => ?_
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, @eq_comm _ 0 (P.sign y), (hS s y hy).1,
        (hS s y hy).2]
    · show H s y = 0 ∧ S s y ≤ 0 ↔ P.height y = 0 ∧ P.sign y ≤ 0
      rw [(hH s y).1]
      exact and_congr_right fun hy => by rw [← not_lt, ← not_lt, (hS s y hy).2]
  have hsm : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff
  have hτc : ContDiff ℝ ∞ τ := hsm.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hκc : ContDiff ℝ ∞ κ := contDiff_const.add (contDiff_const.mul
    ((hsm.comp (contDiff_const.mul contDiff_id)).mul
      (hsm.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))))
  refine ⟨R, ?_, ?_, hsame, ?_, ?_⟩
  · have h1 : τ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h2 : κ 0 = 1 := by
      simp [κ, T, Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))]
    obtain ⟨⟩ := P
    simp [R, H, S, h1, h2]
  · have h1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h2 : κ 1 = 1 := by
      simp [κ, T, Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))]
    have hf := h.filled_eq
    obtain ⟨⟩ := Q
    simp [R, H, S, h1, h2, ← hf]
  · exact ((contMDiff_const.sub (hτc.contMDiff.comp contMDiff_fst)).mul
      (hh.comp contMDiff_snd)).add ((hτc.contMDiff.comp contMDiff_fst).mul
        (hh'.comp contMDiff_snd))
  · exact (hκc.contMDiff.comp contMDiff_fst).mul
      (((contMDiff_const.sub (hτc.contMDiff.comp contMDiff_fst)).mul
        (hs.comp contMDiff_snd)).add ((hτc.contMDiff.comp contMDiff_fst).mul
          (hs'.comp contMDiff_snd)))

end Canon.Sutured.Piece

end
