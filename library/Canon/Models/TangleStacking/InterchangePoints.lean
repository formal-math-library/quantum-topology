import Canon.Models.TangleStacking.JuxtaposedEnds

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A moved labelled point of `T₀` is a labelled point of `T`, when the moved flags of `T₀` are
flags of `T`. -/
theorem exists_labelled_of_placed {T₀ T : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hsub : flagMap m '' ⋃ c, T₀.flagsOf c ⊆ ⋃ c, T.flagsOf c)
    (x : (Fin T₀.bands × I × I) ⊕ (Fin T₀.annuli × Circle × I)) :
    ∃ z, T.toFun z = m (T₀.toFun x) ∧ T.label (compOf z) = T₀.label (compOf x) := by
  have hq : ((fun _ : I => T₀.toFun x), T₀.label (compOf x)) ∈ ⋃ c, T₀.flagsOf c :=
    mem_iUnion.2 ⟨_, _, const_mem_forwardPaths x, rfl⟩
  obtain ⟨c, γ, hγ, e⟩ := mem_iUnion.1 (hsub ⟨_, hq, rfl⟩)
  refine ⟨γ 0, (congrFun (congrArg Prod.fst e) 0).symm, ?_⟩
  rw [compOf_of_mem_forwardPaths hγ 0]
  exact (congrArg Prod.snd e).symm

/-- Every labelled point of a tangle assembled from two families of moved flags is a moved
labelled point of one of them. -/
theorem labelled_point_cases {T T₁ T₂ : RibbonTangle Lab} {m₁ m₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hT : T.IsAssembledFrom ((flagMap m₁ '' ⋃ c, T₁.flagsOf c) ∪
      (flagMap m₂ '' ⋃ c, T₂.flagsOf c)))
    (z : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :
    (∃ x, T.toFun z = m₁ (T₁.toFun x) ∧ T.label (compOf z) = T₁.label (compOf x)) ∨
      ∃ x, T.toFun z = m₂ (T₂.toFun x) ∧ T.label (compOf z) = T₂.label (compOf x) := by
  rcases const_mem_of_isAssembledFrom hT z with h | h
  · exact Or.inl (exists_of_const_mem_image h)
  · exact Or.inr (exists_of_const_mem_image h)

/-- Near the top plane the end segment over a top slot, at one height, lies on one band. -/
theorem exists_band_of_high {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε)
    (hε : ε ≤ 1 / 2) (k : Fin T.target.length) {h : ℝ} (hh : 1 - ε < h) (h1 : h ≤ 1) :
    ∃ b : Fin T.bands, ∀ x₁, InSeg k x₁ → ∃ x, T.toFun x = (x₁, 0, h) ∧ compOf x = .inl b := by
  obtain ⟨⟨b, e⟩, hbe⟩ : ∃ be, T.slot be = .inr k := ⟨_, T.slot.apply_symm_apply _⟩
  have h0 : 0 ≤ h := by linarith
  refine ⟨b, fun x₁ hx => ?_⟩
  cases e
  · set t : I := ⟨1 - h, by linarith, by linarith⟩
    have ht : |(t : ℝ) - (if false then 1 else 0)| = 1 - h := by
      simp only [Bool.false_eq_true, if_false, sub_zero, t]
      exact abs_of_nonneg (by linarith)
    have hb := hT.2.1 b false t ⟨_, sideAt_mem false hx⟩ (by rw [ht]; linarith)
    simp only [hbe] at hb
    refine ⟨.inl (b, t, ⟨_, sideAt_mem false hx⟩), ?_, rfl⟩
    rw [hb, ht, show 1 - (1 - h) = h by ring]
    exact ribbonEnd_sideAt false hx h
  · set t : I := ⟨h, h0, h1⟩
    have ht : |(t : ℝ) - (if true then 1 else 0)| = 1 - h := by
      simp only [if_true, t]
      rw [abs_of_nonpos (by linarith)]
      ring
    have hb := hT.2.1 b true t ⟨_, sideAt_mem true hx⟩ (by rw [ht]; linarith)
    simp only [hbe] at hb
    refine ⟨.inl (b, t, ⟨_, sideAt_mem true hx⟩), ?_, rfl⟩
    rw [hb]
    have ht2 : |(t : ℝ) - (if True then 1 else 0)| = 1 - h := by simpa using ht
    rw [ht2, show 1 - (1 - h) = h by ring]
    exact ribbonEnd_sideAt true hx h

/-- Near the bottom plane the end segment over a bottom slot, at one height, lies on one band. -/
theorem exists_band_of_low {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε)
    (hε : ε ≤ 1 / 2) (k : Fin T.source.length) {h : ℝ} (h0 : 0 ≤ h) (hh : h < ε) :
    ∃ b : Fin T.bands, ∀ x₁, InSeg k x₁ → ∃ x, T.toFun x = (x₁, 0, h) ∧ compOf x = .inl b := by
  obtain ⟨⟨b, e⟩, hbe⟩ : ∃ be, T.slot be = .inl k := ⟨_, T.slot.apply_symm_apply _⟩
  have hh1 : h ≤ 1 := by linarith
  refine ⟨b, fun x₁ hx => ?_⟩
  cases e
  · set t : I := ⟨h, h0, hh1⟩
    have ht : |(t : ℝ) - (if false then 1 else 0)| = h := by
      simp only [Bool.false_eq_true, if_false, sub_zero, t]
      exact abs_of_nonneg h0
    have hb := hT.2.1 b false t ⟨_, sideAt_mem true hx⟩ (by rw [ht]; exact hh)
    simp only [hbe] at hb
    refine ⟨.inl (b, t, ⟨_, sideAt_mem true hx⟩), ?_, rfl⟩
    rw [hb, ht]
    exact ribbonEnd_sideAt true hx h
  · set t : I := ⟨1 - h, by linarith, by linarith⟩
    have ht : |(t : ℝ) - (if true then 1 else 0)| = h := by
      simp only [if_true, t]
      rw [show 1 - h - 1 = -h by ring, abs_neg]
      exact abs_of_nonneg h0
    have hb := hT.2.1 b true t ⟨_, sideAt_mem false hx⟩ (by rw [ht]; exact hh)
    simp only [hbe] at hb
    refine ⟨.inl (b, t, ⟨_, sideAt_mem false hx⟩), ?_, rfl⟩
    rw [hb]
    have ht2 : |(t : ℝ) - (if True then 1 else 0)| = h := by simpa using ht
    rw [ht2]
    exact ribbonEnd_sideAt false hx h

/-- Near the top plane, a point on the end segment over slot `k` has every point of that segment
at its height on its own component. -/
theorem same_band_of_high {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε)
    (hε : ε ≤ 1 / 2) {W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)}
    (hW : 1 - ε < (T.toFun W).2.2) {x₁ : ℝ} (k : ℕ) (hWk : InSeg k (T.toFun W).1)
    (hx₁ : InSeg k x₁) : ∃ x, T.toFun x = (x₁, 0, (T.toFun W).2.2) ∧ compOf x = compOf W := by
  obtain ⟨⟨k', hk'⟩, hy⟩ := inRow_of_high hT hε W hW
  have hkk : k' = k := eq_of_inSeg hk' hWk
  subst hkk
  have h1 := (T.mem_Icc W).2
  obtain ⟨b, hb⟩ := exists_band_of_high hT hε k' hW h1
  obtain ⟨x, hx, hxc⟩ := hb x₁ hx₁
  obtain ⟨w, hw, hwc⟩ := hb _ hWk
  have hWw : W = w := T.isEmbedding.injective (by rw [hw]; ext <;> simp [hy])
  exact ⟨x, hx, by rw [hxc, hWw, hwc]⟩

/-- Near the bottom plane, a point on the end segment over slot `k` has every point of that
segment at its height on its own component. -/
theorem same_band_of_low {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε)
    (hε : ε ≤ 1 / 2) {W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)}
    (hW : (T.toFun W).2.2 < ε) {x₁ : ℝ} (k : ℕ) (hWk : InSeg k (T.toFun W).1)
    (hx₁ : InSeg k x₁) : ∃ x, T.toFun x = (x₁, 0, (T.toFun W).2.2) ∧ compOf x = compOf W := by
  obtain ⟨⟨k', hk'⟩, hy⟩ := inRow_of_low hT hε W hW
  have hkk : k' = k := eq_of_inSeg hk' hWk
  subst hkk
  have h0 := (T.mem_Icc W).1
  obtain ⟨b, hb⟩ := exists_band_of_low hT hε k' h0 hW
  obtain ⟨x, hx, hxc⟩ := hb x₁ hx₁
  obtain ⟨w, hw, hwc⟩ := hb _ hWk
  have hWw : W = w := T.isEmbedding.injective (by rw [hw]; ext <;> simp [hy])
  exact ⟨x, hx, by rw [hxc, hWw, hwc]⟩

end TangleStacking
