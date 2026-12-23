import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.LevelSplit
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.SwapLevels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.FilledSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SheetEuler
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# The Euler characteristic of a sheet by the levels of a lift in a band

Where a sheet map has a lift over the part `-δ ≤ k` of the open piece, and the sheet crosses
`k = -δ`, its Euler characteristic is that of its part in `k ≤ -δ` and those of the levels of the
lift at whole turns in `-δ ≤ k`.

## Main results

* `Canon.Sutured.Piece.IsSheet.eulerCharacteristic_eq_add_levels`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The angle `θ` has value one on the circle at its whole turns only. -/
theorem exp_mul_I_eq_one_iff_turn (θ : ℝ) :
    Complex.exp (θ * Complex.I) = 1 ↔ ∃ n : ℤ, θ = 2 * π * n := by
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have := congrArg Complex.im h
  simpa [mul_comm] using this

/-- An angle that has whole turns only on a connected set has one of them. -/
theorem exists_eq_turn {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsPreconnected K)
    {f : T → ℝ} (hf : ContinuousOn f K) (h : ∀ z ∈ K, ∃ n : ℤ, f z = 2 * π * n) :
    ∃ n : ℤ, ∀ z ∈ K, f z = 2 * π * n := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, fun z hz => hz.elim⟩
  obtain ⟨n, hn⟩ := h x hx
  refine ⟨n, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := h z hz
  by_contra hne
  obtain ⟨v, hv, hno⟩ : ∃ v ∈ uIcc (f x) (f z), ∀ j : ℤ, v ≠ 2 * π * j := by
    refine ⟨2 * π * (min n m : ℤ) + π, ?_, fun j hj => ?_⟩
    · rcases lt_or_gt_of_ne (fun e : n = m => hne (by rw [hm, e])) with hlt | hlt
      · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
        rw [min_eq_left hlt.le, hn, hm]
        exact mem_uIcc.2 (.inl ⟨by linarith [pi_pos], by nlinarith [pi_pos]⟩)
      · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        rw [min_eq_right hlt.le, hn, hm]
        exact mem_uIcc.2 (.inr ⟨by linarith [pi_pos], by nlinarith [pi_pos]⟩)
    · have h2 : ((2 * j - 2 * min n m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast at hj ⊢
        nlinarith [pi_pos]
      have := Int.cast_injective h2
      omega
  obtain ⟨w, hw, hwv⟩ := (hK.image f hf).ordConnected.uIcc_subset (mem_image_of_mem f hx)
    (mem_image_of_mem f hz) hv
  obtain ⟨j, hj⟩ := h w hw
  exact hno j (hwv.symm.trans hj)

/-- Near a point where a map is `exp (i θ)` and one its imaginary part has the differential of
`θ`. -/
theorem mfderiv_im_of_lift {φ : N → ℂ} {θ : N → ℝ} {x : N}
    (hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ x)
    (hev : ∀ᶠ y in 𝓝 x, φ y = Complex.exp (θ y * Complex.I)) (h1 : φ x = 1)
    (v : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v) := by
  have he : (fun y => (φ y).im) =ᶠ[𝓝 x] fun y => Real.sin ((θ y, θ y) : ℝ × ℝ).1 :=
    hev.mono fun y hy => by simp [hy, Complex.exp_ofReal_mul_I_im]
  have hcos : Real.cos (θ x) = 1 := by
    rw [← Complex.exp_ofReal_mul_I_re, ← hev.self_of_nhds, h1, Complex.one_re]
  rw [he.mfderiv_eq]
  have hF := (Real.hasDerivAt_sin ((θ x, θ x) : ℝ × ℝ).1).comp_hasFDerivAt _
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((θ x, θ x) : ℝ × ℝ)))
  refine (mfderiv_comp_pair_apply (F := fun p : ℝ × ℝ => Real.sin p.1) hF hθ hθ v).trans ?_
  simp [hcos]
  rfl

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

namespace Piece

variable {P : Piece N} {φ : N → ℂ} {k θ : N → ℝ} {δ : ℝ}

/-- A sheet with a lift over a band end inside the piece has the Euler characteristic of its part
beyond the end and of the levels of the lift at whole turns. -/
theorem IsSheet.eulerCharacteristic_eq_add_levels (hN : IsOrientableManifold 3 N)
    (hφ : P.IsSheet φ) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hband : {x | -δ ≤ k x} ⊆ {x | 0 < P.height x})
    (hreg : ∀ x, k x = -δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (htr : ∀ x, k x = -δ → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, (φ y).im)) x))
    (hθ : Continuous θ) (hlift : ∀ x, -δ ≤ k x → φ x = Complex.exp (θ x * Complex.I))
    {s : Finset ℤ} (hs : ∀ x (n : ℤ), -δ ≤ k x → θ x = 2 * π * n → n ∈ s) :
    eulerCharacteristic ↥(P.sheet φ) = eulerCharacteristic ↥(P.sheet φ ∩ {x | k x ≤ -δ}) +
      ∑ n ∈ s, eulerCharacteristic ↥{x | -δ ≤ k x ∧ θ x = 2 * π * n} := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hkd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x := fun x => (hk x).mdifferentiableAt hd0
  have him := hφ.contMDiff_im
  have hhd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x := fun x =>
    (P.isCompactSide.contMDiff x).mdifferentiableAt hd0
  have hre : IsOpen {x | 0 < (φ x).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  have hone : ∀ x, 0 ≤ P.height x → (φ x).im = 0 → 0 < (φ x).re → φ x = 1 := fun x h h' h'' =>
    hφ.eq_one_of_im_eq_zero h h' h''.le
  -- the band
  have hc : IsCompact {x | -δ ≤ k x} := P.isCompact_side.of_isClosed_subset
    (isClosed_le continuous_const hk.continuous)
    fun x hx => le_of_lt (show 0 < P.height x from hband hx)
  set s₁ : N → ℝ := fun x => k x + δ with hs₁
  have hs₁d : ∀ x (v : TangentSpace (𝓡 3) x), (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s₁ x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v) := fun x v =>
    (mfderiv_comp_pair_apply (F := fun p : ℝ × ℝ => p.1 + δ) (hasFDerivAt_fst.add_const δ)
      (hkd x) (hkd x) v).trans rfl
  have hs₁c : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₁ := hk.add contMDiff_const
  have hs₁m : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) s₁ x := fun x =>
    (hs₁c x).mdifferentiableAt hd0
  have himm : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x := fun x =>
    (him x).mdifferentiableAt hd0
  have htr₁ : ∀ x, k x = -δ → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (s₁ y, (φ y).im)) x) := fun x hx h1 p => by
    obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair (hkd x) (himm x) (htr x hx h1)
      (show ℝ × ℝ from p).1 (show ℝ × ℝ from p).2
    exact ⟨v, (mfderiv_pair_apply (hs₁m x) (himm x) v).trans
      (Prod.ext ((hs₁d x v).trans hv) hv')⟩
  have hside : Chartwise.IsCompactSide s₁ := by
    refine ⟨hs₁c, fun x hx h0 => ?_, hc.of_isClosed_subset
      (isClosed_le continuous_const hs₁c.continuous) fun x hx => ?_⟩
    · have hx' : k x + δ = 0 := hx
      refine hreg x (by linarith) (ContinuousLinearMap.ext fun v => ?_)
      exact (hs₁d x v).symm.trans (DFunLike.congr_fun h0 v)
    · have hx' : 0 ≤ k x + δ := hx
      show -δ ≤ k x
      linarith
  -- the part beyond the end
  set h₂ : N → ℝ := fun x => P.height x * (-δ - k x) with hh₂
  have hh₂c : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h₂ :=
    P.isCompactSide.contMDiff.mul (contMDiff_const.sub hk)
  have hL : ∀ p q a b : ℝ, (p • -ContinuousLinearMap.snd ℝ ℝ ℝ +
      q • ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b) = p * -b + q * a := fun p q a b => by simp
  have hh₂d : ∀ x (v : TangentSpace (𝓡 3) x), (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₂ x v) =
      P.height x * -(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v) +
        (-δ - k x) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v) := fun x v =>
    (mfderiv_comp_pair_apply (F := fun p : ℝ × ℝ => p.1 * (-δ - p.2))
      (hasFDerivAt_fst.mul (hasFDerivAt_snd.const_sub (-δ))) (hhd x) (hkd x) v).trans (hL _ _ _ _)
  have hh₂iff : ∀ x, 0 ≤ h₂ x ↔ 0 ≤ P.height x ∧ k x ≤ -δ := fun x => by
    refine ⟨fun h => ?_, fun h => mul_nonneg h.1 (by linarith)⟩
    by_cases hkx : -δ ≤ k x
    · have hp : 0 < P.height x := hband hkx
      exact ⟨hp.le, by linarith [(mul_nonneg_iff_of_pos_left hp).1 h]⟩
    · exact ⟨(mul_nonneg_iff_of_pos_right (by linarith)).1 h, by linarith⟩
  have hh₂z : ∀ x, h₂ x = 0 → P.height x = 0 ∧ k x < -δ ∨ 0 < P.height x ∧ k x = -δ := fun x h => by
    rcases mul_eq_zero.1 h with h' | h'
    · exact .inl ⟨h', lt_of_not_ge fun hle => (hband hle).ne' h'⟩
    · exact .inr ⟨hband (show -δ ≤ k x by linarith), by linarith⟩
  have hh₂m : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h₂ x := fun x =>
    (hh₂c x).mdifferentiableAt hd0
  have htr₂ : ∀ x, 0 ≤ P.height x → φ x = 1 → h₂ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, h₂ y)) x) := fun x _ h1 h0 p => by
    rcases hh₂z x h0 with ⟨hx, hne⟩ | ⟨hx, hke⟩
    · obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair (hhd x) (himm x) (hφ.transverse x hx h1)
        ((show ℝ × ℝ from p).2 / (-δ - k x)) (show ℝ × ℝ from p).1
      refine ⟨v, (mfderiv_pair_apply (himm x) (hh₂m x) v).trans
        (Prod.ext hv' ((hh₂d x v).trans ?_))⟩
      rw [hx, zero_mul, zero_add]
      exact (congrArg ((-δ - k x) * ·) hv).trans (mul_div_cancel₀ _ (by linarith))
    · obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair (hkd x) (himm x) (htr x hke h1)
        (-((show ℝ × ℝ from p).2 / P.height x)) (show ℝ × ℝ from p).1
      refine ⟨v, (mfderiv_pair_apply (himm x) (hh₂m x) v).trans
        (Prod.ext hv' ((hh₂d x v).trans ?_))⟩
      rw [hke, sub_self, zero_mul, add_zero]
      exact (congrArg (P.height x * -·) hv).trans
        (by rw [neg_neg]; exact mul_div_cancel₀ _ hx.ne')
  have hside₂ : Chartwise.IsCompactSide h₂ := by
    refine ⟨hh₂c, fun x hx h0 => ?_, P.isCompact_side.of_isClosed_subset
      (isClosed_le continuous_const hh₂c.continuous) fun x hx => ((hh₂iff x).1 hx).1⟩
    rcases hh₂z x hx with ⟨h', hlt⟩ | ⟨h', heq⟩
    · refine P.isCompactSide.regular x h' (ContinuousLinearMap.ext fun v => ?_)
      have := (hh₂d x v).symm.trans (DFunLike.congr_fun h0 v)
      rw [h', zero_mul, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    · refine hreg x heq (ContinuousLinearMap.ext fun v => ?_)
      have := (hh₂d x v).symm.trans (DFunLike.congr_fun h0 v)
      rw [heq, sub_self, zero_mul, add_zero] at this
      exact neg_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h'.ne')
  set A := P.sheet φ ∩ {x | k x ≤ -δ}
  set B := P.sheet φ ∩ {x | -δ ≤ k x}
  obtain ⟨-, a, ha, -⟩ := exists_hasEulerChar_levelPart hN hside₂ him hre (L := A)
    (ext fun x => ⟨fun h => ⟨by simp [h.1.2], (hh₂iff x).2 ⟨h.1.1, h.2⟩, by simp [h.1.2]⟩,
      fun ⟨hr, hh, hi⟩ =>
        ⟨⟨((hh₂iff x).1 hh).1, hone x ((hh₂iff x).1 hh).1 hi hr⟩, ((hh₂iff x).1 hh).2⟩⟩)
    (hφ.isCompact_sheet.inter_right (isClosed_le hk.continuous continuous_const))
    (fun x hx => hφ.regular x hx.1.1 hx.1.2) fun x hx h0 => htr₂ x hx.1.1 hx.1.2 h0
  -- each level
  have hlev : ∀ n : ℤ, ∃ χ, HasEulerChar ↥{x | -δ ≤ k x ∧ θ x = 2 * π * n} χ := fun n => by
    obtain ⟨-, χ, hχ, -⟩ := exists_hasEulerChar_levelPart hN hside him
      (O := {x | 0 < (φ x).re} ∩ {x | |θ x - 2 * π * n| < π})
      (hre.inter (isOpen_lt (hθ.sub continuous_const).abs continuous_const))
      (L := {x | -δ ≤ k x ∧ θ x = 2 * π * n})
      (ext fun x => by
        refine ⟨fun ⟨hkx, hx⟩ => ?_, fun ⟨⟨hr, hn⟩, hkx, hi⟩ => ?_⟩
        · have h1 : φ x = 1 := (hlift x hkx).trans ((exp_mul_I_eq_one_iff_turn _).2 ⟨n, hx⟩)
          exact ⟨⟨by simp [h1], by simp [hx, pi_pos]⟩, show 0 ≤ k x + δ by linarith, by simp [h1]⟩
        · have hkx' : 0 ≤ k x + δ := hkx
          have hkb : -δ ≤ k x := by linarith
          obtain ⟨m, hm⟩ := (exp_mul_I_eq_one_iff_turn _).1
            ((hlift x hkb).symm.trans (hone x (hband hkb).le hi hr))
          have hn' : |θ x - 2 * π * n| < π := hn
          have hlt : |((m - n : ℤ) : ℝ)| < 1 := by
            rw [hm, ← mul_sub, abs_mul, abs_of_pos two_pi_pos] at hn'
            push_cast
            nlinarith [abs_nonneg ((m : ℝ) - n), pi_pos]
          obtain rfl : m = n := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast hlt))
          exact ⟨hkb, hm⟩)
      (hc.inter_right (isClosed_eq hθ continuous_const))
      (fun x hx => hφ.regular x (hband hx.1).le
        ((hlift x hx.1).trans ((exp_mul_I_eq_one_iff_turn _).2 ⟨n, hx.2⟩)))
      fun x hx h0 => surjective_mfderiv_swap_pair (himm x) (hs₁m x)
        (htr₁ x (by have : k x + δ = 0 := h0; linarith)
          ((hlift x hx.1).trans ((exp_mul_I_eq_one_iff_turn _).2 ⟨n, hx.2⟩)))
    exact ⟨χ, hχ⟩
  choose χ hχ using hlev
  have hB : B = ⋃ n ∈ s, {x | -δ ≤ k x ∧ θ x = 2 * π * n} := by
    ext x
    refine ⟨fun ⟨⟨_, h1⟩, hkx⟩ => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := (exp_mul_I_eq_one_iff_turn _).1 ((hlift x hkx).symm.trans h1)
      exact mem_iUnion₂.2 ⟨n, hs x n hkx hn, hkx, hn⟩
    · obtain ⟨n, -, hkx, hn⟩ := mem_iUnion₂.1 h
      exact ⟨⟨(hband hkx).le, (hlift x hkx).trans ((exp_mul_I_eq_one_iff_turn _).2 ⟨n, hn⟩)⟩, hkx⟩
  have hb : HasEulerChar B (∑ n ∈ s, χ n) := by
    rw [hB]
    refine HasEulerChar.biUnion_of_isCompact s
      (fun n _ => hc.inter_right (isClosed_eq hθ continuous_const)) (fun m _ n _ hne =>
        disjoint_left.2 fun x hm hn => hne ?_) fun n _ => hχ n
    exact_mod_cast mul_left_cancel₀ two_pi_pos.ne' (hm.2.symm.trans hn.2)
  have hsplit : IsLevelSplit (P.sheet φ) A B ({x | 0 < (φ x).re} ∩ {x | 0 < P.height x})
      (fun y => (φ y).im) s₁ := {
    isOpen := hre.inter P.isCompactSide.isOpen_pos
    contMDiff_fst := him
    contMDiff_snd := hs₁c
    isCompact := hφ.isCompact_sheet
    isClosed_left := hφ.isCompact_sheet.isClosed.inter (isClosed_le hk.continuous continuous_const)
    isClosed_right := hφ.isCompact_sheet.isClosed.inter (isClosed_le continuous_const hk.continuous)
    union_eq := by
      rw [← inter_union_distrib_left, inter_eq_left]
      exact fun x _ => le_total (k x) (-δ)
    inter_subset := fun x hx => ⟨by simp [hx.1.1.2], hband hx.2.2⟩
    mem_iff := fun x hx => ⟨fun h => by simp [h.2],
      fun h => ⟨hx.2.le, hone x hx.2.le h hx.1⟩⟩
    left_iff := fun x _ hT => ⟨fun h => show k x + δ ≤ 0 by linarith [show k x ≤ -δ from h.2],
      fun h => ⟨hT, show k x ≤ -δ by linarith [show k x + δ ≤ 0 from h]⟩⟩
    right_iff := fun x _ hT => ⟨fun h => show 0 ≤ k x + δ by linarith [show -δ ≤ k x from h.2],
      fun h => ⟨hT, show -δ ≤ k x by linarith [show 0 ≤ k x + δ from h]⟩⟩
    transverse := fun x hx => htr₁ x (le_antisymm hx.1.2 hx.2.2) hx.1.1.2 }
  rw [(hsplit.hasEulerChar ha hb).eulerCharacteristic_eq, ha.eulerCharacteristic_eq,
    Finset.sum_congr rfl fun n _ => ((hχ n).eulerCharacteristic_eq).symm]

end Piece

end Canon.Sutured
