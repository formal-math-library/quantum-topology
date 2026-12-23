import Canon.Models.TangleStacking.StraightZone
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The standard end `ribbonEnd`, for every real `s`. -/
def ribbonEndR (k : ℕ) (up : Bool) (h s : ℝ) : ℝ × ℝ × ℝ :=
  (k + (if up then 1 else -1) * (s - 1 / 2) / 2, 0, h)

/-- On `I`, `ribbonEndR` is `ribbonEnd`. -/
theorem ribbonEndR_coe (k : ℕ) (up : Bool) (h : ℝ) (s : I) :
    ribbonEndR k up h s = ribbonEnd k up h s := rfl

/-- The parameter distance of `t` from the end `e` of a band, signed (`t` itself at the end
`t = 0`, `1 - t` at the end `t = 1`). -/
def endDist (e : Bool) (t : ℝ) : ℝ := if e then 1 - t else t

/-- On `I` the signed distance is the distance. -/
theorem endDist_eq_abs (e : Bool) (t : I) :
    endDist e t = |(t : ℝ) - (if e then 1 else 0)| := by
  have h0 := t.2.1
  have h1 := t.2.2
  cases e
  · simp only [endDist, Bool.false_eq_true, if_false, sub_zero]
    exact (abs_of_nonneg h0).symm
  · simp only [endDist, if_true]
    rw [abs_of_nonpos (by linarith)]
    ring

/-- The affine formula of a band near its end `e`: the end segment over its slot, carried to the
height given by the distance from the end. -/
def bandEnd (T : RibbonTangle Lab) (b : Fin T.bands) (e : Bool) (t s : ℝ) : ℝ × ℝ × ℝ :=
  (T.slot (b, e)).elim (fun k : Fin T.source.length => ribbonEndR k (!e) (endDist e t) s)
    (fun k : Fin T.target.length => ribbonEndR k e (1 - endDist e t) s)

/-- Near its ends a band is given by the affine end formula. -/
theorem toFun_eq_bandEnd {T : RibbonTangle Lab} {ε : ℝ} (hT : StraightAt T ε) (b : Fin T.bands)
    (e : Bool) (t s : I) (ht : endDist e t < ε) :
    T.toFun (.inl (b, t, s)) = bandEnd T b e t s := by
  rw [endDist_eq_abs] at ht
  have hb := hT.2.1 b e t s ht
  unfold bandEnd
  rw [endDist_eq_abs]
  rcases hs : T.slot (b, e) with k | k <;> simp only [hs] at hb <;> exact hb

/-- `ribbonEndR` with an affine height is smooth in `(t, s)`. -/
theorem contDiff_ribbonEndR_affine (k : ℕ) (up : Bool) (a c : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => ribbonEndR k up (a + c * p.1) p.2 := by
  unfold ribbonEndR
  exact (contDiff_const.add ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).div_const
    _)).prodMk (contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul contDiff_fst)))

/-- The signed distance is affine. -/
theorem endDist_eq_affine (e : Bool) (t : ℝ) :
    endDist e t = (if e then 1 else 0) + (if e then -1 else 1) * t := by
  cases e
  · simp only [endDist, Bool.false_eq_true, if_false]
    ring
  · simp only [endDist, if_true]
    ring

/-- The affine end formula is smooth. -/
theorem contDiff_bandEnd (T : RibbonTangle Lab) (b : Fin T.bands) (e : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => bandEnd T b e p.1 p.2 := by
  unfold bandEnd
  cases hs : T.slot (b, e) with
  | inl k =>
    simp only [Sum.elim_inl, endDist_eq_affine]
    exact contDiff_ribbonEndR_affine k (!e) _ _
  | inr k =>
    simp only [Sum.elim_inr, endDist_eq_affine]
    convert contDiff_ribbonEndR_affine k e (1 - (if e then 1 else 0))
      (-(if e then -1 else 1)) using 1
    funext p
    congr 1
    ring

/-- The unit square has unique derivatives. -/
theorem uniqueDiffOn_square : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one

/-- Two differentiable maps that agree on the unit square have the same derivative on it. -/
theorem fderiv_eq_of_eqOn_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ × ℝ → E} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : EqOn f g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) {x : ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : fderiv ℝ f x = fderiv ℝ g x := by
  have h1 := (hf x).hasFDerivAt.hasFDerivWithinAt (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have h2 := ((hg x).hasFDerivAt.hasFDerivWithinAt (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).congr
    (fun y hy => h hy) (h hx)
  exact (uniqueDiffOn_square x hx).eq h1 h2

/-- A band has a normalised smooth extension: equal to the band on the square, with injective
differential there, and equal to the affine end formula on the strips `t < ε` and `t > 1 - ε`. -/
theorem exists_normalBand (T : RibbonTangle Lab) (b : Fin T.bands) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ t s : I, g ((t : ℝ), (s : ℝ)) = T.toFun (.inl (b, t, s))) ∧
      (∀ t s : I, Function.Injective (fderiv ℝ g ((t : ℝ), (s : ℝ)))) ∧
      (∀ t s : ℝ, t < ε → g (t, s) = bandEnd T b false t s) ∧
      (∀ t s : ℝ, 1 - ε < t → g (t, s) = bandEnd T b true t s) := by
  obtain ⟨ε₀, hT⟩ := exists_straightAt T
  obtain ⟨g', hg', hgT, hgi⟩ := T.smooth_band b
  set δ := min ε₀ (1 / 4) / 3 with hδ
  have hε₀ := hT.1
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 12 := by
    have := min_le_right ε₀ (1 / 4)
    rw [hδ]
    linarith
  have hδε : 2 * δ < ε₀ := by
    have := min_le_left ε₀ (1 / 4)
    rw [hδ]
    linarith
  let χ₀ : ℝ → ℝ := fun t => cutoff δ t
  let χ₁ : ℝ → ℝ := fun t => cutoff δ (1 - t)
  let A₀ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => bandEnd T b false p.1 p.2
  let A₁ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => bandEnd T b true p.1 p.2
  let g : ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (1 - χ₀ p.1 - χ₁ p.1) • g' p + χ₀ p.1 • A₀ p + χ₁ p.1 • A₁ p
  have hc₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => χ₀ p.1 :=
    (contDiff_cutoff δ).comp contDiff_fst
  have hc₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => χ₁ p.1 :=
    (contDiff_cutoff δ).comp (contDiff_const.sub contDiff_fst)
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    ((((contDiff_const.sub hc₀).sub hc₁).smul hg').add (hc₀.smul (contDiff_bandEnd T b false))).add
      (hc₁.smul (contDiff_bandEnd T b true))
  have hsq : EqOn g g' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have hgt : g' (t, s) = T.toFun (.inl (b, ⟨t, ht⟩, ⟨s, hs⟩)) := hgT ⟨t, ht⟩ ⟨s, hs⟩
    have e₀ : χ₀ t • (A₀ (t, s) - g' (t, s)) = 0 := by
      by_cases h2 : 2 * δ ≤ t
      · simp only [χ₀, cutoff_of_ge hδ0 h2, zero_smul]
      · push Not at h2
        have : A₀ (t, s) = g' (t, s) := by
          rw [hgt]
          exact (toFun_eq_bandEnd hT b false ⟨t, ht⟩ ⟨s, hs⟩
            (by simp only [endDist, Bool.false_eq_true, if_false]; linarith)).symm
        rw [this, sub_self, smul_zero]
    have e₁ : χ₁ t • (A₁ (t, s) - g' (t, s)) = 0 := by
      by_cases h2 : 2 * δ ≤ 1 - t
      · simp only [χ₁, cutoff_of_ge hδ0 h2, zero_smul]
      · push Not at h2
        have : A₁ (t, s) = g' (t, s) := by
          rw [hgt]
          exact (toFun_eq_bandEnd hT b true ⟨t, ht⟩ ⟨s, hs⟩
            (by simp only [endDist, if_true]; linarith)).symm
        rw [this, sub_self, smul_zero]
    have : g (t, s) = g' (t, s) + χ₀ t • (A₀ (t, s) - g' (t, s)) +
        χ₁ t • (A₁ (t, s) - g' (t, s)) := by
      simp only [g, smul_sub, sub_smul, one_smul]
      abel
    rw [this, e₀, e₁, add_zero, add_zero]
  refine ⟨δ, hδ0, by linarith, g, hg, fun t s => ?_, fun t s => ?_, fun t s ht => ?_,
    fun t s ht => ?_⟩
  · rw [hsq ⟨t.2, s.2⟩]
    exact hgT t s
  · rw [fderiv_eq_of_eqOn_square (hg.differentiable (by simp)) (hg'.differentiable (by simp))
      hsq ⟨t.2, s.2⟩]
    exact hgi t s
  · have h0 : χ₀ t = 1 := cutoff_of_le hδ0 ht.le
    have h1 : χ₁ t = 0 := cutoff_of_ge hδ0 (by linarith)
    simp only [g, h0, h1, sub_self, zero_smul, one_smul, zero_add, add_zero, A₀]
  · have h0 : χ₀ t = 0 := cutoff_of_ge hδ0 (by linarith)
    have h1 : χ₁ t = 1 := cutoff_of_le hδ0 (by linarith)
    simp only [g, h0, h1, sub_zero, sub_self, zero_smul, one_smul, zero_add, A₁]

end TangleStacking
