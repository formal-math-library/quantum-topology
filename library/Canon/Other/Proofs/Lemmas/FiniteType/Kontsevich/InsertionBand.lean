import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionHeight
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionSplit
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Window

/-!
# The zigzag on the squeezed strand

The pushed curves with the zigzag on the strand are a band insertion into the straightened
curves: outside the band nothing changed, and inside only the strand moves horizontally.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff ComplexConjugate

namespace Canon.Kontsevich

variable {n : ℕ}

/-- The signed rate of a chord depends only on the germs of the curves at its two ends. -/
lemma signedRate_congr {γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : (Fin n × ℝ) × (Fin n × ℝ)} (h₁ : γ c.1.1 =ᶠ[𝓝 c.1.2] γ' c.1.1)
    (h₂ : γ c.2.1 =ᶠ[𝓝 c.2.2] γ' c.2.1) : signedRate γ c = signedRate γ' c := by
  have key : ∀ a : Fin n × ℝ, γ a.1 =ᶠ[𝓝 a.2] γ' a.1 →
      downSign γ a = downSign γ' a ∧ branchDeriv γ a = branchDeriv γ' a ∧
        positionAt γ a = positionAt γ' a := fun a h => by
    have hs : heightSpeed γ a = heightSpeed γ' a := (h.fun_comp height).deriv_eq
    refine ⟨by simp [downSign, hs], ?_, congrArg horizontal h.eq_of_nhds⟩
    rw [branchDeriv, branchDeriv, hs]
    exact congrArg (· / _) (h.fun_comp horizontal).deriv_eq
  obtain ⟨a₁, b₁, c₁⟩ := key c.1 h₁
  obtain ⟨a₂, b₂, c₂⟩ := key c.2 h₂
  simp [signedRate, chordRate, a₁, b₁, c₁, a₂, b₂, c₂]

namespace InsertionData

variable {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} (D : InsertionData γ i)

/-- The pushed curves with the zigzag on the strand. -/
def zigzagCurves (ε : ℝ) : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
  replaceHeight (D.push 1 ε) i D.newHeight

/-- Pushing by nothing changes nothing. -/
lemma push_zero (ε : ℝ) : D.push 0 ε = γ := by
  funext c s
  ext j
  fin_cases j <;> simp [push, placed, pushPos, horizontal, height]

/-- The height of the zigzag curves on a component. -/
lemma height_comp_zigzagCurves (ε : ℝ) (c : Fin n) :
    height ∘ D.zigzagCurves ε c = if c = i then D.newHeight else height ∘ γ c := by
  rcases eq_or_ne c i with rfl | hc
  · simp [zigzagCurves]
  · simp [zigzagCurves, replaceHeight_of_ne _ hc, hc, D.height_comp_push]

/-- The horizontal positions of the zigzag curves are the pushed ones. -/
lemma horizontal_comp_zigzagCurves (ε : ℝ) (c : Fin n) :
    horizontal ∘ D.zigzagCurves ε c = D.pushPos 1 ε c := by
  have hp : horizontal ∘ D.push 1 ε c = D.pushPos 1 ε c :=
    funext fun s => D.horizontal_push 1 ε c s
  rcases eq_or_ne c i with rfl | hc
  · simp [zigzagCurves, hp]
  · simp [zigzagCurves, replaceHeight_of_ne _ hc, hp]

/-- At every point the height is either unchanged near it, or the point is on the strand within
`δ` of its level and its new height is that close as well. -/
lemma newHeight_cases (s : ℝ) :
    D.newHeight s = height (γ i s) ∨
      |D.offset i s| < D.δ ∧ D.P i s = 1 ∧ |D.newHeight s - height (γ i D.s₀)| ≤ D.δ := by
  by_cases h : D.δ ≤ |D.offset i s| ∨ D.P i s = 0
  · exact .inl (D.newHeight_eq_self h)
  push Not at h
  have hP : D.P i s = 1 := by
    rcases D.straight.ind i s (show |D.offset i s| ≤ D.η by
      linarith [h.1, D.small.2.1, D.delta_pos]) with ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e h.2
  refine .inr ⟨h.1, hP, ?_⟩
  have hσ : |D.σ| = 1 := by rcases D.sign with e | e <;> simp [e]
  have hz := abs_le.2 (zigzag_mapsTo (show D.σ * D.offset i s / D.δ ∈ Icc (-1 : ℝ) 1 from by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos D.delta_pos, div_le_one D.delta_pos, abs_mul, hσ,
      one_mul]
    exact h.1.le))
  have heq : D.newHeight s - height (γ i D.s₀) =
      D.σ * D.δ * zigzag (D.σ * D.offset i s / D.δ) := by
    simp only [newHeight, hP, offset]; ring
  rw [heq, abs_mul, abs_mul, hσ, one_mul, abs_of_pos D.delta_pos]
  exact mul_le_of_le_one_right D.delta_pos.le hz

/-- The band is the same for the old and the new heights, and outside it they are equal. -/
lemma height_zigzagCurves (ε : ℝ) (c : Fin n) (s : ℝ) :
    (height (D.zigzagCurves ε c s) ∉
        Icc (height (γ i D.s₀) - 4 * D.δ) (height (γ i D.s₀) + 4 * D.δ) ↔
      4 * D.δ < |D.offset c s|) ∧
    (4 * D.δ < |D.offset c s| → D.zigzagCurves ε c =ᶠ[𝓝 s] D.push 1 0 c) := by
  have hh : height (D.zigzagCurves ε c s) = if c = i then D.newHeight s else height (γ c s) := by
    have := congrFun (D.height_comp_zigzagCurves ε c) s
    split_ifs at this ⊢ <;> exact this
  refine ⟨?_, fun hx => ?_⟩
  · rw [hh, mem_Icc, offset, lt_abs]
    rcases eq_or_ne c i with rfl | hc
    · rw [if_pos rfl]
      rcases D.newHeight_cases s with h | ⟨h1, -, h3⟩
      · rw [h]; constructor
        · intro h'
          by_contra hn
          push Not at hn
          exact h' ⟨by linarith [hn.2], by linarith [hn.1]⟩
        · rintro (h' | h') ⟨l, r⟩ <;> linarith
      · rw [offset, abs_lt] at h1
        rw [abs_le] at h3
        refine iff_of_false (fun h' => h' ⟨?_, ?_⟩) ?_
        · linarith [D.delta_pos]
        · linarith [D.delta_pos]
        · rintro (h' | h') <;> linarith [D.delta_pos]
    · rw [if_neg hc]; constructor
      · intro h'
        by_contra hn
        push Not at hn
        exact h' ⟨by linarith [hn.2], by linarith [hn.1]⟩
      · rintro (h' | h') ⟨l, r⟩ <;> linarith
  · filter_upwards [((D.contDiff_offset c).continuous.abs.continuousAt).eventually
      (lt_mem_nhds hx)] with y hy
    have ht : D.tilt c y = 0 := by
      have h4 : (0 : ℝ) < 4 * D.δ := by linarith [D.delta_pos]
      have : zigzagBlend (D.offset c y / (4 * D.δ)) = 0 := zigzagBlend_eq_zero (by
        rw [abs_div, abs_of_pos h4, one_le_div h4]; exact hy.le)
      simp [tilt, this]
    have hp : D.pushPos 1 ε c y = D.pushPos 1 0 c y := by simp [pushPos, ht]
    rcases eq_or_ne c i with rfl | hc
    · have hn : D.newHeight y = height (γ c y) :=
        D.newHeight_eq_self (.inl (by linarith [D.delta_pos]))
      ext j
      fin_cases j <;> simp [zigzagCurves, withHeight, push, placed, hp, hn]
    · ext j
      fin_cases j <;> simp [zigzagCurves, replaceHeight_of_ne _ hc, push, placed, hp]

/-- In the band the pushed position is the target plus `ε` times the tilt, and the targets are
constant. -/
lemma pushPos_eq_band (ε : ℝ) {c : Fin n} {s : ℝ} (hx : |D.offset c s| < D.η / 2) :
    D.pushPos 1 ε c =ᶠ[𝓝 s] fun y => D.T c s + (ε : ℂ) * D.tilt c y := by
  filter_upwards [((D.contDiff_offset c).continuous.abs.continuousAt).eventually
    (gt_mem_nhds hx), (D.straight.const c s (show |D.offset c s| ≤ D.η by
      linarith [D.eta_pos])).1] with y hy hT
  simp [pushPos, D.weight_eq_one hy.le, hT]

/-- Off the strand the tilt vanishes in the band. -/
lemma tilt_eq_zero {c : Fin n} {s : ℝ} (hx : |D.offset c s| ≤ D.η) (hP : D.P c s = 0) :
    D.tilt c =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
  filter_upwards [(D.straight.const c s hx).2] with y hy
  simp [tilt, hy, hP]

/-- A parameter of the first period on the strand lies within `ρ` of its middle. -/
lemma strand_mem {c : Fin n} {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hx : |D.offset c s| ≤ D.η)
    (hP : D.P c s = 1) : c = i ∧ |s - D.s₀| < D.ρ := by
  rcases D.straight.ind c s hx with ⟨-, -, hc, k, hk⟩ | ⟨h, -⟩
  · refine ⟨hc, ?_⟩
    rw [abs_lt] at hk
    have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [hs.2, D.mem.1, hk.1]
    have h2 : (k : ℝ) < 1 := by linarith [hs.1, D.mem.2, hk.2]
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    rw [abs_lt]; simpa using hk
  · rw [hP] at h; exact absurd h one_ne_zero

/-- The straightened curves are joined to the given ones by a Morse deformation. -/
theorem deformation_push : MorseDeformation γ (D.push 1 0) :=
  ⟨fun c u => D.push u 0 c, fun c =>
    contDiff_placed (D.contDiff_pushPos 0 c) ((D.contDiff_height_comp c).comp contDiff_snd),
    fun _ hu => D.isMorseCurves_push hu ⟨le_rfl, zero_le_one⟩,
    fun c => ⟨congrFun (D.push_zero 0) c, rfl⟩⟩

/-- For every positive slope the zigzag curves are Morse and joined to the zigzag on the given
curves by a Morse deformation. -/
theorem deformation_zigzagCurves {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    MorseDeformation (replaceHeight γ i D.newHeight) (D.zigzagCurves ε) := by
  obtain ⟨a, b, ha, ha', hb', hb, hch, -, -⟩ := D.exists_interval (k := 1) ⟨one_pos, by norm_num⟩
  have hchar : ∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ D.δ ↔ s ∈ Icc a b) := fun s hs => by
    simpa using (hch s hs).1
  have hε' : ε ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hε
  have hMorse : ∀ u ∈ Icc (0 : ℝ) 1,
      IsMorseCurves (replaceHeight (D.push u ε) i D.newHeight) := by
    intro u hu
    have hW := D.exists_window hu hε' (.inr hε.1) ha ha' hb' hb hchar
    refine hW.isMorseCurves_replaceHeight (D.isMorseCurves_push hu hε') ?_
      (D.critical_newHeight ha hb hchar).2
    refine D.isWindowHeight_newHeight (D.height_comp_push u ε i) hchar (k := 0) (by simp)
      (by simp) subset_rfl fun s hs => ?_
    have h := abs_le.1 ((hchar s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).2 hs)
    simp only [offset] at h
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun c u => replaceHeight (D.push u ε) i D.newHeight c, fun c => ?_, hMorse,
    fun c => ⟨by simp [D.push_zero], rfl⟩⟩
  rcases eq_or_ne c i with rfl | hc
  · have : (uncurry fun u => replaceHeight (D.push u ε) c D.newHeight c) = fun p : ℝ × ℝ =>
        (!₂[(D.pushPos p.1 ε c p.2).re, (D.pushPos p.1 ε c p.2).im, D.newHeight p.2] :
          EuclideanSpace ℝ (Fin 3)) := by
      funext p; ext j; fin_cases j <;> simp [Function.uncurry_def, withHeight, push, placed]
    rw [this]
    exact contDiff_placed (D.contDiff_pushPos ε c) (D.contDiff_newHeight.1.comp contDiff_snd)
  · have : (uncurry fun u => replaceHeight (D.push u ε) i D.newHeight c) = fun p : ℝ × ℝ =>
        (!₂[(D.pushPos p.1 ε c p.2).re, (D.pushPos p.1 ε c p.2).im, height (γ c p.2)] :
          EuclideanSpace ℝ (Fin 3)) := by
      funext p; ext j; fin_cases j <;> simp [Function.uncurry_def, replaceHeight_of_ne _ hc, push,
          placed]
    rw [this]
    exact contDiff_placed (D.contDiff_pushPos ε c) ((D.contDiff_height_comp c).comp contDiff_snd)

open scoped Classical in
/-- The limiting rates: those of the zigzag curves, without the chords in the band that leave the
window `[a, b]`. -/
def limitRate (a b : ℝ) (c : (Fin n × ℝ) × (Fin n × ℝ)) : ℂ :=
  if height (D.zigzagCurves 1 c.1.1 c.1.2) ∈
      Ioo (height (γ i D.s₀) - 4 * D.δ) (height (γ i D.s₀) + 4 * D.δ) ∧
    ¬((c.1.1 = i ∧ c.1.2 ∈ Icc a b) ∧ c.2.1 = i ∧ c.2.2 ∈ Icc a b) then 0
  else signedRate (D.zigzagCurves 1) c

/-- The zigzag curves are a band insertion into the straightened curves. -/
theorem isBandInsertion {a b : ℝ} (ha : D.s₀ - D.ρ < a) (hab : a ≤ b) (hb : b < D.s₀ + D.ρ)
    (hch : ∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ 4 * D.δ ↔ s ∈ Icc a b) ∧
      (|D.offset i s| < 4 * D.δ ↔ s ∈ Ioo a b)) :
    IsBandInsertion (D.push 1 0) (D.zigzagCurves 1) (D.limitRate a b) i a b
      (height (γ i D.s₀) - 4 * D.δ) (height (γ i D.s₀) + 4 * D.δ) := by
  classical
  have hflat : IsMorseCurves (D.push 1 0) := D.deformation_push.right
  have hzig : IsMorseCurves (D.zigzagCurves 1) :=
    (D.deformation_zigzagCurves ⟨one_pos, le_rfl⟩).right
  set J := Icc (height (γ i D.s₀) - 4 * D.δ) (height (γ i D.s₀) + 4 * D.δ)
  -- a point outside the band is the same for both families
  have hout : ∀ a : Fin n × ℝ, heightAt (D.zigzagCurves 1) a ∉ J ∨ heightAt (D.push 1 0) a ∉ J →
      D.zigzagCurves 1 a.1 =ᶠ[𝓝 a.2] D.push 1 0 a.1 := by
    intro a h
    have hx : 4 * D.δ < |D.offset a.1 a.2| := by
      rcases h with h | h
      · exact (D.height_zigzagCurves 1 a.1 a.2).1.1 h
      · simp only [heightAt, D.height_push, J, mem_Icc, not_and_or, not_le] at h
        rw [offset, lt_abs]
        rcases h with h | h
        · exact .inr (by linarith)
        · exact .inl (by linarith)
    exact (D.height_zigzagCurves 1 a.1 a.2).2 hx
  have heq : ∀ a t, t ∉ J →
      (heightAt (D.zigzagCurves 1) a = t ↔ heightAt (D.push 1 0) a = t) := by
    intro a t ht
    constructor <;> intro h
    · rw [← h]; exact congrArg height ((hout a (.inl (h ▸ ht))).eq_of_nhds).symm
    · rw [← h]; exact congrArg height (hout a (.inr (h ▸ ht))).eq_of_nhds
  have hspeed : ∀ a t, t ∉ J → heightAt (D.push 1 0) a = t →
      heightSpeed (D.zigzagCurves 1) a = heightSpeed (D.push 1 0) a := fun a t ht h =>
    ((hout a (.inr (h ▸ ht))).fun_comp height).deriv_eq
  refine
    { smooth := hflat.smooth
      periodic := hflat.periodic
      smooth' := hzig.smooth
      periodic' := hzig.periodic
      le := hab
      mem_Ioo := ⟨⟨by linarith [D.mem.1], by linarith [D.mem.2]⟩,
        ⟨by linarith [D.mem.1], by linarith [D.mem.2]⟩⟩
      levels_eq := fun t ht => ?_
      chordsAt_eq := fun t ht => ?_
      window := fun s hs => ?_
      window_end := fun s hs hmem => ?_
      rate_out := fun t ht c hc => ?_
      rate_in := fun t ht c hc hn => ?_
      vanish := fun t ht c hc => ?_ }
  · refine and_congr (exists_congr fun a => heq a t ht) (forall_congr' fun a => ?_)
    constructor <;> intro h e
    · rw [← hspeed a t ht e]; exact h ((heq a t ht).2 e)
    · rw [hspeed a t ht ((heq a t ht).1 e)]; exact h ((heq a t ht).1 e)
  · ext c
    simp only [chordsAt, mem_ofPred_eq, heq _ t ht]
  · by_contra h
    have h1 := (D.height_zigzagCurves 1 i s).1.1 h
    have h2 := ((hch s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).1).2 hs
    linarith
  · have hn : |s - D.s₀| ≤ D.ρ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ((hch s hn).2).1 ?_
    refine (((hch s hn).1).2 hs).lt_of_ne fun e => ?_
    have hh : heightAt (D.zigzagCurves 1) (i, s) = height (γ i s) := by
      have := congrFun (D.height_comp_zigzagCurves 1 i) s
      rw [if_pos rfl] at this
      exact this.trans (D.newHeight_eq_self (.inl (by rw [e]; linarith [D.delta_pos])))
    rw [hh] at hmem
    simp only [offset] at e
    rcases abs_eq (show (0 : ℝ) ≤ 4 * D.δ by linarith [D.delta_pos]) |>.1 e with e | e <;>
      linarith [hmem.1, hmem.2]
  · have h1 : heightAt (D.zigzagCurves 1) c.1 ∉ J := hc.2.2.1 ▸ ht
    have h2 : heightAt (D.zigzagCurves 1) c.2 ∉ J := hc.2.2.2.1 ▸ ht
    rw [limitRate, if_neg fun h => h1 (Ioo_subset_Icc_self h.1)]
    exact signedRate_congr (hout c.1 (.inl h1)) (hout c.2 (.inl h2))
  · rw [limitRate, if_pos ⟨(show height (D.zigzagCurves 1 c.1.1 c.1.2) = t from hc.2.2.1).symm ▸ ht,
      hn⟩]
  · have hzero : ∀ a : Fin n × ℝ, heightAt (D.push 1 0) a = t → branchDeriv (D.push 1 0) a = 0 := by
      intro a ha
      have hx : |D.offset a.1 a.2| < D.η / 2 := by
        simp only [heightAt, D.height_push] at ha
        rw [offset, abs_lt, ha]
        constructor <;> linarith [ht.1, ht.2, D.small.2.1]
      have hd : deriv (horizontal ∘ D.push 1 0 a.1) a.2 = 0 := by
        rw [show horizontal ∘ D.push 1 0 a.1 = D.pushPos 1 0 a.1 from
          funext fun y => D.horizontal_push 1 0 a.1 y, (D.pushPos_eq_band 0 hx).deriv_eq]
        simp
      simp [branchDeriv, hd]
    simp [signedRate, chordRate, hzero c.1 hc.2.2.1, hzero c.2 hc.2.2.2.1]

end InsertionData

end Canon.Kontsevich
