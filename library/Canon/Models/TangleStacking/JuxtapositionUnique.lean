import Canon.Models.TangleStacking.FlagCompose
import Canon.Models.TangleStacking.CornerMax

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The gluing lemma: along the levels there is one smooth horizontal map with positive slope
that carries the first placing of `T₁` and `T₂` to the second. The prescribed map is increasing at
every level (the separating curves `g`, `g'`), smooth near the two compact families of points
(`f₁' ∘ f₁⁻¹`, `f₂' ∘ f₂⁻¹`), and is continued smoothly and increasingly across the gap. -/
theorem exists_glue {T₁ T₂ : RibbonTangle Lab} {f₁ f₂ f₁' f₂' : ℝ × ℝ → ℝ} {g g' : C(ℝ, ℝ)}
    (hf₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) (hf₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂)
    (hf₁' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁')
    (hf₂' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂')
    (hp₁ : ∀ p, 0 < fderiv ℝ f₁ p (1, 0)) (hp₂ : ∀ p, 0 < fderiv ℝ f₂ p (1, 0))
    (hp₁' : ∀ p, 0 < fderiv ℝ f₁' p (1, 0)) (hp₂' : ∀ p, 0 < fderiv ℝ f₂' p (1, 0))
    (hg₁ : ∀ x, f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2) < g (T₁.toFun x).2.2)
    (hg₂ : ∀ x, g (T₂.toFun x).2.2 < f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2))
    (hg₁' : ∀ x, f₁' ((T₁.toFun x).1, (T₁.toFun x).2.2) < g' (T₁.toFun x).2.2)
    (hg₂' : ∀ x, g' (T₂.toFun x).2.2 < f₂' ((T₂.toFun x).1, (T₂.toFun x).2.2)) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ p, 0 < fderiv ℝ φ p (1, 0)) ∧
      (∀ x, φ (f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2), (T₁.toFun x).2.2) =
        f₁' ((T₁.toFun x).1, (T₁.toFun x).2.2)) ∧
      ∀ x, φ (f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2) =
        f₂' ((T₂.toFun x).1, (T₂.toFun x).2.2) := by
  obtain ⟨K₁, hK₁, ⟨m₁, hm₁, hK₁p⟩, hK₁f⟩ :=
    exists_extension_on_box hf₁ hp₁ (R := fstBound T₁ + 1) (by linarith [fstBound_nonneg T₁])
  obtain ⟨K₂, hK₂, ⟨m₂, hm₂, hK₂p⟩, hK₂f⟩ :=
    exists_extension_on_box hf₂ hp₂ (R := fstBound T₂ + 1) (by linarith [fstBound_nonneg T₂])
  obtain ⟨A, hA, hAp, hAK⟩ := exists_comp_levelInverse hf₁' hp₁' hK₁ hm₁ hK₁p
  obtain ⟨B, hB, hBp, hBK⟩ := exists_comp_levelInverse hf₂' hp₂' hK₂ hm₂ hK₂p
  have hA₁ : ∀ x, A (f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2), (T₁.toFun x).2.2) =
      f₁' ((T₁.toFun x).1, (T₁.toFun x).2.2) := fun x => by
    rw [← hK₁f _ _ ((abs_fst_le_fstBound T₁ x).trans (by linarith)) (T₁.mem_Icc x).1
      (T₁.mem_Icc x).2]
    exact hAK _ _
  have hB₂ : ∀ x, B (f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2) =
      f₂' ((T₂.toFun x).1, (T₂.toFun x).2.2) := fun x => by
    rw [← hK₂f _ _ ((abs_fst_le_fstBound T₂ x).trans (by linarith)) (T₂.mem_Icc x).1
      (T₂.mem_Icc x).2]
    exact hBK _ _
  have hgc : Continuous fun p : ℝ × ℝ => g p.2 := g.continuous.comp continuous_snd
  have hgc' : Continuous fun p : ℝ × ℝ => g' p.2 := g'.continuous.comp continuous_snd
  obtain ⟨η₁, hη₁, e₁⟩ := exists_margin T₁ hf₁.continuous hgc hg₁
  obtain ⟨η₂, hη₂, e₂⟩ := exists_margin T₂ hgc hf₂.continuous hg₂
  obtain ⟨μ₁, hμ₁, d₁⟩ := exists_margin T₁ hf₁'.continuous hgc' hg₁'
  obtain ⟨μ₂, hμ₂, d₂⟩ := exists_margin T₂ hgc' hf₂'.continuous hg₂'
  obtain ⟨U₁, hU₁0, hU₁⟩ := exists_abs_le_on T₁ hf₁.continuous
  obtain ⟨U₂, -, hU₂⟩ := exists_abs_le_on T₂ hf₂.continuous
  obtain ⟨V₁, hV₁0, hV₁⟩ := exists_abs_le_on T₁ hf₁'.continuous
  obtain ⟨V₂, -, hV₂⟩ := exists_abs_le_on T₂ hf₂'.continuous
  set η := min η₁ η₂ with hηdef
  have hη : 0 < η := lt_min hη₁ hη₂
  set μ := min μ₁ μ₂ with hμdef
  have hμ : 0 < μ := lt_min hμ₁ hμ₂
  set U := max U₁ U₂ with hUdef
  have hU0 : 0 ≤ U := hU₁0.trans (le_max_left _ _)
  set V := max V₁ V₂ with hVdef
  have hV0 : 0 ≤ V := hV₁0.trans (le_max_left _ _)
  obtain ⟨θ, hθ⟩ := exists_polynomial_near_of_continuousOn 0 1 g g.continuous.continuousOn
    (η / 2) (by positivity)
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g' g'.continuous.continuousOn
    (μ / 4) (by positivity)
  set ε := μ / (4 * (U + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεu : ∀ u, |u| ≤ U → |ε * u| ≤ μ / 4 := fun u hu => by
    rw [abs_mul, abs_of_pos hε]
    calc ε * |u| ≤ ε * (U + 1) := by gcongr; linarith
      _ = μ / 4 := by rw [hεdef]; field_simp
  set lam := 2 * (V + μ + 1) / η with hlamdef
  have hlam : 0 < lam := by positivity
  have hlamη : lam * (η / 2) = V + μ + 1 := by rw [hlamdef]; field_simp
  set w := μ / 2 with hwdef
  have hw : 0 < w := by positivity
  set M : ℝ × ℝ → ℝ := fun p => P.eval p.2 + ε * p.1 with hMdef
  set N : ℝ × ℝ → ℝ := fun p => lam * (p.1 - θ.eval p.2) with hNdef
  have hM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M :=
    ((contDiff_polyEval P).comp contDiff_snd).add (contDiff_const.mul contDiff_fst)
  have hN : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) N :=
    contDiff_const.mul (contDiff_fst.sub ((contDiff_polyEval θ).comp contDiff_snd))
  have hMp : ∀ p, 0 < fderiv ℝ M p (1, 0) := by
    rintro ⟨x, h⟩
    have hd : HasDerivAt (fun x => M (x, h)) (ε * 1) x :=
      ((hasDerivAt_id x).const_mul ε).const_add (P.eval h)
    exact fderiv_pos_of_hasDerivAt hM hd (by linarith)
  have hNp : ∀ p, 0 < fderiv ℝ N p (1, 0) := by
    rintro ⟨x, h⟩
    have hd : HasDerivAt (fun x => N (x, h)) (lam * 1) x :=
      ((hasDerivAt_id x).sub_const (θ.eval h)).const_mul lam
    exact fderiv_pos_of_hasDerivAt hN hd (by linarith)
  have hX := contDiff_cornerMin w hA hM
  have hY := contDiff_cornerMin w hB hN
  refine ⟨fun p => cornerMax w (cornerMin w (A p) (M p)) (cornerMin w (B p) (N p)),
    contDiff_cornerMax w hX hY,
    fderiv_cornerMax_pos w hX hY (fderiv_cornerMin_pos w hA hM hAp hMp)
      (fderiv_cornerMin_pos w hB hN hBp hNp), fun x => ?_, fun x => ?_⟩
  ·
    have hI := T₁.mem_Icc x
    have e := e₁ x
    have d := d₁ x
    have hu := hU₁ x
    have hv := hV₁ x
    have hθx := abs_lt.1 (hθ _ hI)
    have hPx := abs_lt.1 (hP _ hI)
    dsimp only at e d hu hv
    have hεx := abs_le.1 (hεu _ (hu.trans (le_max_left _ _)))
    have hvV := abs_le.1 (hv.trans (le_max_left V₁ V₂))
    have hηle : η ≤ η₁ := min_le_left _ _
    have hμle : μ ≤ μ₁ := min_le_left _ _
    have hXe : cornerMin w (A (f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2), (T₁.toFun x).2.2))
        (M (f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2), (T₁.toFun x).2.2)) =
        f₁' ((T₁.toFun x).1, (T₁.toFun x).2.2) := by
      rw [hA₁ x]
      refine cornerMin_of_le hw ?_
      simp only [hMdef, hwdef]
      linarith
    have hNle : N (f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2), (T₁.toFun x).2.2) ≤
        f₁' ((T₁.toFun x).1, (T₁.toFun x).2.2) - w / 2 := by
      simp only [hNdef, hwdef]
      have h1 : f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2) - θ.eval (T₁.toFun x).2.2 ≤ -(η / 2) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
      linarith
    show cornerMax w (cornerMin w _ _) (cornerMin w _ _) = _
    rw [hXe]
    exact cornerMax_of_le hw ((cornerMin_le hw _ _).trans hNle)
  ·
    have hI := T₂.mem_Icc x
    have e := e₂ x
    have d := d₂ x
    have hu := hU₂ x
    have hv := hV₂ x
    have hθx := abs_lt.1 (hθ _ hI)
    have hPx := abs_lt.1 (hP _ hI)
    dsimp only at e d hu hv
    have hεx := abs_le.1 (hεu _ (hu.trans (le_max_right _ _)))
    have hvV := abs_le.1 (hv.trans (le_max_right V₁ V₂))
    have hηle : η ≤ η₂ := min_le_right _ _
    have hμle : μ ≤ μ₂ := min_le_right _ _
    have hYe : cornerMin w (B (f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2))
        (N (f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2)) =
        f₂' ((T₂.toFun x).1, (T₂.toFun x).2.2) := by
      rw [hB₂ x]
      refine cornerMin_of_le hw ?_
      simp only [hNdef, hwdef]
      have h1 : η / 2 ≤ f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2) - θ.eval (T₂.toFun x).2.2 := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
      linarith
    have hMle : M (f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2) ≤
        f₂' ((T₂.toFun x).1, (T₂.toFun x).2.2) - w / 2 := by
      simp only [hMdef, hwdef]
      linarith
    show cornerMax w (cornerMin w _ _) (cornerMin w _ _) = _
    rw [hYe]
    refine cornerMax_of_ge hw ?_
    have := cornerMin_le hw (A (f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2))
      (M (f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2))
    linarith

/-- Juxtaposition is unique up to isotopy: two juxtapositions of `T₁` and `T₂` with the ends
`T₁.source ++ T₂.source`, `T₁.target ++ T₂.target` are isotopic. -/
theorem IsJuxtaposition.isotopic {T₁ T₂ T T' : RibbonTangle Lab}
    (hs : T.source = T₁.source ++ T₂.source) (ht : T.target = T₁.target ++ T₂.target)
    (hs' : T'.source = T₁.source ++ T₂.source) (ht' : T'.target = T₁.target ++ T₂.target)
    (h : T₁.IsJuxtaposition T₂ T) (h' : T₁.IsJuxtaposition T₂ T') : T.Isotopic T' := by
  obtain ⟨f₁, f₂, g, hf₁, hf₂, hp₁, hp₂, hg₁, hg₂, hA⟩ := h
  obtain ⟨f₁', f₂', g', hf₁', hf₂', hp₁', hp₂', hg₁', hg₂', hA'⟩ := h'
  obtain ⟨φ, hφ, hφp, e₁, e₂⟩ :=
    exists_glue hf₁ hf₂ hf₁' hf₂' hp₁ hp₂ hp₁' hp₂' hg₁ hg₂ hg₁' hg₂'
  refine isotopic_of_isAssembledFrom_image hφ hφp hA ?_ (hs'.trans hs.symm) (ht'.trans ht.symm)
  rw [Set.image_union, image_flagMap_comp e₁, image_flagMap_comp e₂]
  exact hA'

end TangleStacking
