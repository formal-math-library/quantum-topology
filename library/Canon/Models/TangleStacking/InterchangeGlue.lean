import Canon.Models.TangleStacking.SeamSeparation

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A point of the row of `n` segments lies left of `n - ¾`. -/
theorem le_of_inRow {n : ℕ} {x : ℝ} (hx : InRow n x) : x ≤ (n : ℝ) - 3 / 4 := by
  obtain ⟨k, hk⟩ := hx
  have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  linarith [hk.2]

/-- A point of a row of segments lies right of `-¼`. -/
theorem ge_of_inRow {n : ℕ} {x : ℝ} (hx : InRow n x) : -1 / 4 ≤ x := by
  obtain ⟨k, hk⟩ := hx
  have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  linarith [hk.1]

/-- A point of a stacking is a squeezed point of the lower or of the upper factor. -/
theorem stack_point_cases {A A' AA' : RibbonTangle Lab} (hAA' : A.IsStacking A' AA')
    (x : (Fin AA'.bands × I × I) ⊕ (Fin AA'.annuli × Circle × I)) :
    (∃ W, (AA'.toFun x).1 = (A.toFun W).1 ∧ (AA'.toFun x).2.1 = (A.toFun W).2.1 ∧
      (AA'.toFun x).2.2 = (A.toFun W).2.2 / 2) ∨
    ∃ W, (AA'.toFun x).1 = (A'.toFun W).1 ∧ (AA'.toFun x).2.1 = (A'.toFun W).2.1 ∧
      (AA'.toFun x).2.2 = (1 + (A'.toFun W).2.2) / 2 := by
  rcases labelled_point_cases hAA' x with ⟨W, hW, -⟩ | ⟨W, hW, -⟩
  · exact Or.inl ⟨W, by rw [hW], by rw [hW], by rw [hW]⟩
  · exact Or.inr ⟨W, by rw [hW], by rw [hW], by rw [hW]⟩

/-- The level map of the interchange law: one smooth map with positive horizontal slope that is
the seam blend of `f₁, f₁'` on the placed points of `A ≫ A'` and the seam blend of `f₂, f₂'`
moved by `nA` on the placed points of `B ≫ B'`. -/
theorem exists_interchange_glue {A B A' B' AA' BB' : RibbonTangle Lab}
    {f₁ f₂ f₁' f₂' F₁ F₂ : ℝ × ℝ → ℝ} {gAB gA'B' gR : C(ℝ, ℝ)}
    (hf₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) (hf₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂)
    (hf₁' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁')
    (hf₂' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂')
    (hF₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁) (hF₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₂)
    (hp₁ : ∀ p, 0 < fderiv ℝ f₁ p (1, 0)) (hp₂ : ∀ p, 0 < fderiv ℝ f₂ p (1, 0))
    (hp₁' : ∀ p, 0 < fderiv ℝ f₁' p (1, 0)) (hp₂' : ∀ p, 0 < fderiv ℝ f₂' p (1, 0))
    (hP₁ : ∀ p, 0 < fderiv ℝ F₁ p (1, 0)) (hP₂ : ∀ p, 0 < fderiv ℝ F₂ p (1, 0))
    (hs₁ : ∀ x, f₁ ((A.toFun x).1, (A.toFun x).2.2) < gAB (A.toFun x).2.2)
    (hs₂ : ∀ x, gAB (B.toFun x).2.2 < f₂ ((B.toFun x).1, (B.toFun x).2.2))
    (hs₁' : ∀ x, f₁' ((A'.toFun x).1, (A'.toFun x).2.2) < gA'B' (A'.toFun x).2.2)
    (hs₂' : ∀ x, gA'B' (B'.toFun x).2.2 < f₂' ((B'.toFun x).1, (B'.toFun x).2.2))
    (hsR₁ : ∀ x, F₁ ((AA'.toFun x).1, (AA'.toFun x).2.2) < gR (AA'.toFun x).2.2)
    (hsR₂ : ∀ x, gR (BB'.toFun x).2.2 < F₂ ((BB'.toFun x).1, (BB'.toFun x).2.2))
    (hAA' : A.IsStacking A' AA') (hBB' : B.IsStacking B' BB') (hA : A.target = A'.source)
    {η : ℝ} (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hεA : StraightAt A (4 * η))
    (hεA' : StraightAt A' (4 * η)) (hεB : StraightAt B (4 * η)) (hεB' : StraightAt B' (4 * η)) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ p, 0 < fderiv ℝ φ p (1, 0)) ∧
      (∀ x, φ (F₁ ((AA'.toFun x).1, (AA'.toFun x).2.2), (AA'.toFun x).2.2) =
        seamBlend f₁ f₁' 0 η ((AA'.toFun x).1, (AA'.toFun x).2.2)) ∧
      ∀ y, φ (F₂ ((BB'.toFun y).1, (BB'.toFun y).2.2), (BB'.toFun y).2.2) =
        seamBlend f₂ f₂' (A.target.length : ℝ) η ((BB'.toFun y).1, (BB'.toFun y).2.2) := by
  set nA : ℝ := (A.target.length : ℝ) with hnA
  obtain ⟨VA, hVA, hVAp, hVAe⟩ := exists_valueMap AA' hF₁ (contDiff_seamBlend hf₁ hf₁' 0 η) hP₁
    (fderiv_seamBlend_pos hf₁ hf₁' hp₁ hp₁' 0 hη)
  obtain ⟨VB, hVB, hVBp, hVBe⟩ := exists_valueMap BB' hF₂ (contDiff_seamBlend hf₂ hf₂' nA η) hP₂
    (fderiv_seamBlend_pos hf₂ hf₂' hp₂ hp₂' nA hη)
  have hlenA : A'.source.length = A.target.length := by rw [hA]
  have hv₁ : ∀ x, VA (F₁ ((AA'.toFun x).1, (AA'.toFun x).2.2), (AA'.toFun x).2.2) <
      seamCurve gAB gA'B' (nA - 1 / 2) η (AA'.toFun x).2.2 := fun x => by
    rw [hVAe x, seamCurve_apply]
    refine seamBlend_lt_seamBlend hη ?_ ?_ ?_
    · intro hh
      rcases stack_point_cases hAA' x with ⟨W, h1, -, h3⟩ | ⟨W, h1, -, h3⟩
      · rw [h1, h3, show 2 * ((A.toFun W).2.2 / 2) = (A.toFun W).2.2 by ring]
        exact hs₁ W
      · exfalso
        have := (A'.mem_Icc W).1
        rw [h3] at hh
        linarith
    · intro hh
      rcases stack_point_cases hAA' x with ⟨W, h1, -, h3⟩ | ⟨W, h1, -, h3⟩
      · exfalso
        have := (A.mem_Icc W).2
        rw [h3] at hh
        linarith
      · rw [h1, h3, show 2 * ((1 + (A'.toFun W).2.2) / 2) - 1 = (A'.toFun W).2.2 by ring]
        exact hs₁' W
    · intro h1 h2
      rcases stack_point_cases hAA' x with ⟨W, e1, -, e3⟩ | ⟨W, e1, -, e3⟩
      · rw [e3] at h1
        have hr := (inRow_of_high hεA hη2 W (by linarith)).1
        have := le_of_inRow hr
        rw [e1]
        linarith
      · rw [e3] at h2
        have hr := (inRow_of_low hεA' hη2 W (by linarith)).1
        rw [hlenA] at hr
        have := le_of_inRow hr
        rw [e1]
        linarith
  have hv₂ : ∀ y, seamCurve gAB gA'B' (nA - 1 / 2) η (BB'.toFun y).2.2 <
      VB (F₂ ((BB'.toFun y).1, (BB'.toFun y).2.2), (BB'.toFun y).2.2) := fun y => by
    rw [hVBe y, seamCurve_apply]
    refine seamBlend_lt_seamBlend hη ?_ ?_ ?_
    · intro hh
      rcases stack_point_cases hBB' y with ⟨W, h1, -, h3⟩ | ⟨W, h1, -, h3⟩
      · rw [h1, h3, show 2 * ((B.toFun W).2.2 / 2) = (B.toFun W).2.2 by ring]
        exact hs₂ W
      · exfalso
        have := (B'.mem_Icc W).1
        rw [h3] at hh
        linarith
    · intro hh
      rcases stack_point_cases hBB' y with ⟨W, h1, -, h3⟩ | ⟨W, h1, -, h3⟩
      · exfalso
        have := (B.mem_Icc W).2
        rw [h3] at hh
        linarith
      · rw [h1, h3, show 2 * ((1 + (B'.toFun W).2.2) / 2) - 1 = (B'.toFun W).2.2 by ring]
        exact hs₂' W
    · intro h1 h2
      rcases stack_point_cases hBB' y with ⟨W, e1, -, e3⟩ | ⟨W, e1, -, e3⟩
      · rw [e3] at h1
        have := ge_of_inRow (inRow_of_high hεB hη2 W (by linarith)).1
        rw [e1]
        linarith
      · rw [e3] at h2
        have := ge_of_inRow (inRow_of_low hεB' hη2 W (by linarith)).1
        rw [e1]
        linarith
  obtain ⟨φ, hφ, hφp, e₁, e₂⟩ := exists_glue_families (g := gR)
    (g' := seamCurve gAB gA'B' (nA - 1 / 2) η)
    (continuous_placed AA' hF₁.continuous) (continuous_placed BB' hF₂.continuous)
    (fun x => AA'.mem_Icc x) (fun y => BB'.mem_Icc y) hVA hVB hVAp hVBp hsR₁ hsR₂ hv₁ hv₂
  exact ⟨φ, hφ, hφp, fun x => (e₁ x).trans (hVAe x), fun y => (e₂ y).trans (hVBe y)⟩

/-- Near a plane of `T`, where `T` is the whole end segment over slot `k` on one band at height
`hT`, and the placing `m` acts there by an increasing `f` carrying segment `k` onto segment `j`:
every point `v` of segment `j` at the placed height is a point of `S` on the placed band, with its
label. -/
theorem exists_placed_on_seg {T S : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hsub : flagMap m '' ⋃ c, T.flagsOf c ⊆ ⋃ c, S.flagsOf c) {f : ℝ → ℝ} {hT c : ℝ}
    (hm : ∀ W, (T.toFun W).2.2 = hT →
      m (T.toFun W) = (f (T.toFun W).1, (T.toFun W).2.1, c))
    {W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)} {k j : ℕ}
    (hband : ∀ x₁, InSeg k x₁ → ∃ W', T.toFun W' = (x₁, 0, hT) ∧ compOf W' = compOf W)
    (hfc : Continuous f) (hl : f ((k : ℝ) - 1 / 4) = (j : ℝ) - 1 / 4)
    (hr : f ((k : ℝ) + 1 / 4) = (j : ℝ) + 1 / 4) {v : ℝ} (hv : InSeg j v) :
    ∃ z, S.toFun z = (v, 0, c) ∧ S.label (compOf z) = T.label (compOf W) := by
  obtain ⟨x₁, hx₁, hfx⟩ := intermediate_value_Icc
    (show (k : ℝ) - 1 / 4 ≤ k + 1 / 4 by linarith) hfc.continuousOn
    (show v ∈ Icc (f ((k : ℝ) - 1 / 4)) (f ((k : ℝ) + 1 / 4)) by rw [hl, hr]; exact hv)
  obtain ⟨W', hW', hc⟩ := hband x₁ hx₁
  obtain ⟨z, hz, hlab⟩ := exists_labelled_of_placed hsub W'
  refine ⟨z, ?_, by rw [hlab, hc]⟩
  rw [hz, hm W' (by rw [hW']), hW']
  simp only [hfx]

end TangleStacking
