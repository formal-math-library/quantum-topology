/-
A return that is thin in a part of multiplicity two, without stretches back in the other part.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.SegmentReturn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TautReverse
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThinLevel
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveTurns

/-!
# Thin returns in a part of multiplicity two

A stretch of a return back to its side in a part of multiplicity two where the return is thin
winds zero times, so it lifts to a closed path on the torus of the part and is no piece of a taut
circle. Hence the return crosses the part at its two unit levels, at both unless it keeps one, and
it is a straight wave if it has no stretch back in the other part.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.re_ne_of_thin`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.hasLevel_of_not_isLevelThrough`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_isStraightWave_of_thin`
-/

open Set Function

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {α β : Fin 3 → ℤ} {i : Fin 3} {c : ℝ → ℂ} {a b : ℝ}

/-- A thin segment run backwards is thin. -/
theorem IsThinIn.comp_neg (h : IsThinIn α β i c a b) :
    IsThinIn α β i (fun t => c (-t)) (-b) (-a) := by
  intro k hk t₁ t₂ h₁ h₂ h₃ hin x₁ x₂ hx₁ hx₂ e₁ e₂
  have := h k hk (-t₂) (-t₁) (by linarith) (by linarith) (by linarith)
    (fun t ht => by simpa using hin (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) x₂ x₁ hx₂ hx₁
    e₂ e₁
  rw [← abs_neg] at this
  exact le_trans (le_of_eq (by congr 1; ring)) this

/-- A segment whose reverse keeps a level keeps it. -/
theorem IsLevelThrough.of_comp_neg {d : ℤ}
    (h : IsLevelThrough d i (fun t => c (-t)) (-b) (-a)) : IsLevelThrough d i c a b := by
  intro k s t hk has hst htb hs ht hin
  have := h k (-t) (-s) hk (by linarith) (by linarith) (by linarith) (by simpa using ht)
    (by simpa using hs) fun x hx => hin (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa using this.symm

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {F : LevelFrame L A A' D D' α β}
  {γ : C(ℝ, L)}

/-- The times of a return on the lines are finitely many. -/
theorem IsReturn.finite_sideTimes (h : F.IsReturn (fun t => (γ t : M)) a b c)
    (hγ : IsCrossingCircle (D := D) γ) (hlen : b ≤ a + 1)
    (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) :
    {t ∈ Ioo a b | ∃ m : ℤ, (c t).re = (m : ℝ) / 2}.Finite := by
  refine Set.Finite.of_finite_image (f := γ) (hfin.subset ?_) fun x hx y hy e =>
    hγ.eq_of_abs_lt e (abs_lt.2 ⟨by linarith [hx.1.2, hy.1.1], by linarith [hx.1.1, hy.1.2]⟩)
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨mem_range_self t, ?_⟩
  show (γ t : M) ∈ D'
  rw [← (h.lift t ht.1).2]
  exact (F.chart_mem_dividing _ (h.lift t ht.1).1).2 ht.2

variable {W : M → Circle} {G : M → Circle × Circle} {R : M → ℝ}

/-- **No stretch back at the same height.** -/
theorem IsReturn.floor_ne_of_back (h : F.IsReturn (fun t => (γ t : M)) a b c)
    (hT : F.IsTautCircle γ) (hM : F.IsPartMap i W G R) (hi : i ≠ 0) (hlen : b ≤ a + 1) {k : ℤ}
    (hk : stripPart k = i) {u w : ℝ} (hau : a < u) (huw : u < w) (hwb : w < b)
    (hin : ∀ t ∈ Ioo u w, (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) {x : ℤ}
    (hx : x = 0 ∨ x = 1) (hu : (c u).re = (k + x) / 2) (hw : (c w).re = (k + x) / 2) :
    ⌊(c u).im⌋ ≠ ⌊(c w).im⌋ := by
  intro hfl
  have hsub : ∀ t ∈ Icc u w, t ∈ Ioo a b := fun t ht => ⟨hau.trans_le ht.1, ht.2.trans_lt hwb⟩
  obtain ⟨θ, hθc, hθ, heq⟩ := F.exists_closed_lift_of_passage hM.continuousOn
    (fun y hy hy' => (hM.eq_one_iff y hy).2 hy') hk huw
    (h.continuousOn.mono fun t ht => Ioo_subset_Icc_self (hsub t ht))
    (fun t ht => (h.lift t (hsub t ht)).1) hin hx hu hw hfl
  obtain ⟨hp, -⟩ := h.isPiece_passage hM.isPartTurn hk hau huw hwb hin hx hx hu hw
  exact hT.essential i hi G hM.continuousOn hM.eq_one_iff hM.injOn hM.image_eq hM.fst_eq_one u w hp
    (by linarith) θ hθc (fun t ht => by rw [← (h.lift t (hsub t ht)).2]; exact hθ t ht) heq

/-- **A thin return has no stretch back in a part of multiplicity two.** -/
theorem IsReturn.re_ne_of_thin (h : F.IsReturn (fun t => (γ t : M)) a b c)
    (hT : F.IsTautCircle γ) (hM : F.IsPartMap i W G R) (hi : i ≠ 0) (hβ : β i = 2)
    (hlen : b ≤ a + 1) (hthin : IsThinIn α β i c a b) {k : ℤ} (hk : stripPart k = i) {u w : ℝ}
    (hau : a < u) (huw : u < w) (hwb : w < b)
    (hin : ∀ t ∈ Ioo u w, (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2))
    (hu : c u ∈ stripSides k) : (c w).re ≠ (c u).re := by
  intro heq
  obtain ⟨x, hx, ex⟩ : ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ (c u).re = (k + x) / 2 := by
    rcases hu with g | g
    exacts [⟨0, .inl rfl, by simpa using g⟩, ⟨1, .inr rfl, by simpa using g⟩]
  have h1 := hthin k hk u w hau huw hwb hin x x hx hx ex (heq.trans ex)
  rw [hβ, sub_self, mul_zero, zero_add, abs_le] at h1
  exact h.floor_ne_of_back hT hM hi hlen hk hau huw hwb hin hx ex (heq.trans ex) (by omega)

/-- A stretch across a strip gives a level there. -/
theorem IsReturn.hasLevel_of_stretch (h : F.IsReturn (fun t => (γ t : M)) a b c) {k : ℤ} {u w : ℝ}
    (hau : a < u) (huw : u < w) (hwb : w < b)
    (hin : ∀ t ∈ Ioo u w, (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) {d : ℤ}
    (hd : (c u).re = k / 2 ∧ (c w).re = (k + 1) / 2 ∧ ⌊(c w).im⌋ = ⌊(c u).im⌋ + d ∨
      (c u).re = (k + 1) / 2 ∧ (c w).re = k / 2 ∧ ⌊(c u).im⌋ = ⌊(c w).im⌋ + d) :
    HasLevel (F.crossingEnds γ k) d := by
  have hu' : u ∈ Ioo a b := ⟨hau, huw.trans hwb⟩
  have hw' : w ∈ Ioo a b := ⟨hau.trans huw, hwb⟩
  have hside : c u ∈ stripSides k ∧ c w ∈ stripSides k := by
    rcases hd with ⟨e₁, e₂, -⟩ | ⟨e₁, e₂, -⟩
    exacts [⟨.inl e₁, .inr e₂⟩, ⟨.inr e₁, .inl e₂⟩]
  have hp : F.IsPassage γ k u w c := ⟨huw, h.continuousOn.mono
    (Icc_subset_Icc hau.le hwb.le), hin, fun t ht => (h.lift t ⟨hau.trans ht.1,
      ht.2.trans hwb⟩).2, hside.1, hside.2⟩
  have hgap : ∀ {τ : ℝ}, τ ∈ Ioo a b → ∀ {m : ℤ}, (c τ).re = m / 2 → IsGap (c τ).im :=
    fun hτ m hm => isGap_of_notMem_spots hm (h.lift _ hτ).1
  rcases hd with ⟨e₁, e₂, e⟩ | ⟨e₁, e₂, e⟩
  · exact ⟨((c u).im, (c w).im), ⟨u, w, c, hp, .inl ⟨Complex.ext e₁ rfl, Complex.ext e₂ rfl⟩⟩,
      hgap hu' e₁, hgap hw' (m := k + 1) (by push_cast; exact e₂), e⟩
  · exact ⟨((c w).im, (c u).im), ⟨u, w, c, hp, .inr ⟨Complex.ext e₁ rfl, Complex.ext e₂ rfl⟩⟩,
      hgap hw' e₂, hgap hu' (m := k + 1) (by push_cast; exact e₁), e⟩

/-- **A thin return off one unit level has the other.** -/
theorem IsReturn.hasLevel_of_not_isLevelThrough (h : F.IsReturn (fun t => (γ t : M)) a b c)
    (hT : F.IsTautCircle γ) (hM : F.IsPartMap i W G R) (hi : i ≠ 0) (hβ : β i = 2) {e : ℤ}
    (he1 : α i + 2 * e = -1) (hlen : b ≤ a + 1) (hthin : IsThinIn α β i c a b) {d : ℤ}
    (hd : d = e ∨ d = e + 1) (hlev : ¬IsLevelThrough d i c a b) {k₀ : ℤ}
    (hk₀ : stripPart k₀ = i) : HasLevel (F.crossingEnds γ k₀) (2 * e + 1 - d) := by
  simp only [IsLevelThrough, not_forall] at hlev
  obtain ⟨k, u, w, hk, hau, huw, hwb, hu, hw, hin, hne⟩ := hlev
  rw [F.crossingEnds_eq_of_stripPart (hk₀.trans hk.symm)]
  have hturn := h.re_ne_of_thin hT hM hi hβ hlen hthin hk hau huw hwb hin hu
  obtain ⟨x₁, hx₁, e₁⟩ : ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ (c u).re = (k + x) / 2 := by
    rcases hu with g | g
    exacts [⟨0, .inl rfl, by simpa using g⟩, ⟨1, .inr rfl, by simpa using g⟩]
  obtain ⟨x₂, hx₂, e₂⟩ : ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ (c w).re = (k + x) / 2 := by
    rcases hw with g | g
    exacts [⟨0, .inl rfl, by simpa using g⟩, ⟨1, .inr rfl, by simpa using g⟩]
  have hthin' := hthin k hk u w hau huw hwb hin x₁ x₂ hx₁ hx₂ e₁ e₂
  rw [sideLevel_of_re e₁, sideLevel_of_re e₂] at hne
  have hlev' : ⌊(c u).im⌋ - d * x₁ ≠ ⌊(c w).im⌋ - d * x₂ := fun g => hne (by rw [g])
  rw [hβ, abs_le] at hthin'
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
  · exact absurd (e₂.trans e₁.symm) hturn
  · exact h.hasLevel_of_stretch hau huw hwb hin (.inl ⟨by simpa using e₁, by simpa using e₂,
      by omega⟩)
  · exact h.hasLevel_of_stretch hau huw hwb hin (.inr ⟨by simpa using e₁, by simpa using e₂,
      by omega⟩)
  · exact absurd (e₂.trans e₁.symm) hturn

/-- **A thin return without stretches back in the other part is a straight wave.** -/
theorem IsReturn.exists_isStraightWave_of_thin [T2Space M]
    (h : F.IsReturn (fun t => (γ t : M)) a b c)
    (hT : F.IsTautCircle γ) (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3}
    (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r) (hM : F.IsPartMap q W G R) (hβ : β q = 2)
    (hlen : b ≤ a + 1) (hthin : IsThinIn α β q c a b) {k P α₀ : ℤ} (hP : 1 ≤ P)
    (hk : (c a).re = (k : ℝ) / 2) (hrise : c b = c a + (P + α₀ * Complex.I))
    (hback : ∀ j u w, stripPart j = r → a < u → u < w → w < b → F.IsPassage γ j u w c →
      (c u).re ≠ (c w).re) :
    ∃ a₁ b₁ s, F.IsStraightWave γ a a₁ b₁ b c k P α₀ s := by
  refine h.exists_isStraightWave hT hP hlen hk hrise
    (h.finite_sideTimes hT.isCrossingCircle hlen hfin) fun u w hau huw hwb m hm hoff hw => ?_
  obtain ⟨j, hp, -, -⟩ := h.exists_isPassage hau.le huw hwb.le hm hw hoff
  have hcases : stripPart j = q ∨ stripPart j = r := by
    unfold stripPart
    split_ifs <;> fin_cases q <;> fin_cases r <;> simp at hq hr hqr ⊢
  rcases hcases with hj | hj
  · exact h.re_ne_of_thin hT hM hq hβ hlen hthin hj hau huw hwb hp.re_mem hp.left_mem
      (hw.trans hm.symm)
  · exact hback j u w hj hau huw hwb hp (hm.trans hw.symm)

end LevelFrame

end Manifold3.SeifertIsotopy

end
