/-
Framed functions on an interval.
-/
import Canon.Lemmas.Published5.CubeFunction
import Canon.Lemmas.Published5.FoldFunction
import Canon.Lemmas.Published5.IsolatedFraming

/-!
# Framed functions on an interval

The interval from `-2` to `2`, cut at its ends, is a one-dimensional bordism, an identity.  The
functions `t + c χ t` on it, for a function `χ` that vanishes near the ends and changes slowly, are
framed functions without critical points.  The function `t³` is one with a birth-death point.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

variable {l : ℕ} {s : ExtSimplex l}

theorem mem_fibre_intervalBord {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (0 + 1))} :
    v ∈ fibre (intervalBord l).M s ↔ height v ∈ Ioo (-2) 2 := Fin.forall_fin_one

section Slide

variable {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ t, |deriv χ t| < 1)
  (h0 : ∀ t, 1 ≤ |t| → χ t = 0) {c : ℝ} (hc : |c| ≤ 1)

include hχ hχ' h0 hc

/-- The function `t + c χ t` can be cut at the ends of the interval, if `χ` vanishes there. -/
theorem isCut_interval {f : fibre (intervalBord l).M s → ℝ}
    (hf : ∀ b, f b = height b.1 + c * χ (height b.1)) : IsCut (intervalBord l) s f :=
  isCut_slide hχ hχ' h0 (fun _ => hc) (fun _ i => i.elim0) hf

/-- The function `t + c χ t` is a framed function on the interval, if `χ` vanishes near the
ends. -/
theorem exists_intervalFunction (s : ExtSimplex l) :
    ∃ F : BordFramedFunction (intervalBord l) s,
      (∀ b, F.toFun b = height b.1 + c * χ (height b.1)) ∧ F.IsTypical (-1) :=
  exists_slideFunction hχ hχ' h0 (fun _ => hc) (fun _ i => i.elim0) contDiff_const s

end Slide

/-- The function `t³` is a framed function on the interval.  Its only critical point is a
birth-death point of index `0`. -/
theorem exists_heightCubed (s : ExtSimplex l) : ∃ F : BordFramedFunction (intervalBord l) s,
    (∀ b, F.toFun b = height b.1 ^ 3) ∧ ∀ c, F.IsTypical c ↔ 0 < c := by
  obtain ⟨F, h1, h1'⟩ := exists_framedFunctionOn_cube (.fold 1 0 (one_pow 2)) s
  have h2 : ∀ b, F.toFun b = height b.1 ^ 3 := fun b => by
    obtain ⟨b, hb⟩ := b
    obtain ⟨x, rfl⟩ := (boxEquiv 0).surjective b
    exact (h1 x hb).trans (sub_eq_self.2 (zero_mul _))
  have hm : StrictMono fun t : ℝ => t ^ 3 := Odd.strictMono_pow (by decide)
  refine ⟨⟨F, fun b t ht => ?_, fun _ i => i.elim0, fun b i hb => ?_⟩, h2, fun c =>
    ⟨fun h => ?_, fun hc b => ?_⟩⟩
  · have ht' : t ^ 3 = t := by
      rcases ht with rfl | rfl
      · change (-1 : ℝ) ^ 3 = -1
        norm_num
      · exact one_pow 3
    have h3 := hm.lt_iff_lt (a := height b.1) (b := t)
    have h4 := hm.lt_iff_lt (a := t) (b := height b.1)
    simp only [ht'] at h3 h4
    rw [h2]
    exact ⟨h3, h4⟩
  · obtain ⟨b, hbS⟩ := b
    obtain ⟨x, rfl⟩ := (boxEquiv 0).surjective b
    refine ⟨_, _, h1' x hbS, (FramedFunction.isRegularPoint_translateFun_iff x _).2
      (FramedFunction.isRegularPoint_foldFun_iff.2 fun h3 => ?_)⟩
    have h4 : x 0 = 0 := by simpa using h3
    obtain rfl : i = 0 := Fin.eq_zero i
    change x 0 ≤ -1 ∨ 1 ≤ x 0 at hb
    rw [h4] at hb
    norm_num at hb
  · have hz : boxEquiv 0 0 ∈ fibre (intervalBord l).M s :=
      mem_fibre_intervalBord.2 (by norm_num [height])
    have h3 := FramedFunctionOn.isKTypicalAt_of_isOfClass (isSmoothEmbedding_boxEquiv 0) hz
      (Eventually.of_forall fun u _ => (boxEquiv 0).surjective u) h h1
    rcases h3 (FramedFunction.isRegularPoint_foldFun_iff.not.2 (by simp)) with h4 | ⟨j, h4, -⟩
    · exact (not_isNondegenerateCriticalPoint_of_isBirthDeathPoint
        FramedFunction.isBirthDeathPoint_foldFun_zero h4.1).elim
    · exact (Int.natCast_nonneg j).trans_lt h4
  · obtain ⟨b, hb⟩ := b
    obtain ⟨x, rfl⟩ := (boxEquiv 0).surjective b
    refine ⟨_, _, FramedFunction.IsKTypical.translate (fun y hy => Or.inr ⟨0, hc, ?_⟩) x, h1' x hb⟩
    have h3 : y = 0 := by
      have h4 := not_not.1 (FramedFunction.isRegularPoint_foldFun_iff.not.1 hy)
      ext i
      obtain rfl : i = 0 := Fin.eq_zero i
      simpa using h4
    rw [h3]
    exact FramedFunction.isBirthDeathPoint_foldFun_zero

/-- The functions `t + c(s) χ t` are a smooth family of framed functions if and only if `c` is
smooth. -/
theorem isFramedFamily_interval_iff {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h0 : χ 0 ≠ 0)
    {c : ExtSimplex l → ℝ} {F : ∀ s, BordFramedFunction (intervalBord l) s}
    (hF : ∀ s b, (F s).toFun b = height b.1 + c s * χ (height b.1))
    (hF' : ∀ s, (F s).IsTypical (-1)) : IsFramedFamily F ↔ ExtSimplex.IsSmooth c := by
  have hh : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (0 + 1)) => height v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Fin.last 0) : Fin 0 ⊕ Fin (0 + 1))).contDiff
  constructor
  · intro h
    have hmem : ∀ x : Fin (l + 1) → ℝ, ∑ i, (x i + (1 - ∑ j, x j) / ((l : ℝ) + 1)) = 1 :=
      fun x => by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    let P (x : Fin (l + 1) → ℝ) : ExtSimplex l := ⟨_, hmem x⟩
    have hP : ContDiff ℝ ∞ fun x => (P x).1 := contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i).add
      ((contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)).div_const _)
    have hPs : ∀ s : ExtSimplex l, P s.1 = s := fun s => Subtype.ext <| funext fun i => by
      change s.1 i + (1 - ∑ j, s.1 j) / _ = s.1 i
      rw [s.2, sub_self, zero_div, add_zero]
    refine ⟨c ∘ P, contDiff_iff_contDiffAt.2 fun x => ?_, fun s => congrArg c (hPs s)⟩
    have hz : ∀ s, (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (0 + 1))) ∈ fibre (intervalBord l).M s :=
      fun s => mem_fibre_intervalBord.2 (by norm_num [height])
    obtain ⟨g, hg, h1⟩ := h.1 ⟨(P x, 0), hz _⟩
    have h2 : Continuous fun y => (⟨(P y, 0), hz _⟩ : {p : ExtSimplex l ×
        EuclideanSpace ℝ (Fin 0 ⊕ Fin (0 + 1)) // p.2 ∈ fibre (intervalBord l).M p.1}) :=
      ((hP.continuous.subtype_mk _).prodMk continuous_const).subtype_mk _
    have h3 : ContDiff ℝ ∞ fun y => g ((P y).1, 0) / χ 0 :=
      (hg.comp (hP.prodMk contDiff_const)).div_const _
    refine h3.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h2.continuousAt.eventually h1] with y hy
    rw [hF] at hy
    rw [Function.comp_apply, eq_div_iff h0, ← hy]
    simp [height]
  · rintro ⟨C, hC, hCc⟩
    refine ⟨fun p => ⟨fun q => height q.2 + C q.1 * χ (height q.2),
      (hh.comp contDiff_snd).add ((hC.comp contDiff_fst).mul (hχ.comp (hh.comp contDiff_snd))),
      Eventually.of_forall fun q => ?_⟩, hasCompatibleFrames_of_isRegularPoint fun s b => ?_⟩
    · rw [hF, ← hCc]
    · obtain ⟨φ, G, hG, h⟩ := hF' s b
      refine ⟨φ, G, by_contra fun h' => ?_, h⟩
      rcases hG 0 h' with ⟨-, h1⟩ | ⟨j, h1, -⟩ <;> omega

end Published5
