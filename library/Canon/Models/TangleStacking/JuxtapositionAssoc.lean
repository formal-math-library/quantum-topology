import Canon.Models.TangleStacking.JuxtapositionUnique
import Canon.Models.TangleStacking.AssembledTrans

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

/-- A strict inequality of continuous functions on a compact space holds with a margin. -/
theorem exists_margin_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X] {F G : X → ℝ}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ x, F x < G x) :
    ∃ η, 0 < η ∧ ∀ x, F x + η ≤ G x := by
  rcases isEmpty_or_nonempty X with he | hne
  · exact ⟨1, one_pos, fun x => (IsEmpty.false x).elim⟩
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hG.sub hF).continuousOn
    refine ⟨G x₀ - F x₀, sub_pos.2 (h x₀), fun x => ?_⟩
    have := isMinOn_iff.1 hx₀ x (mem_univ x)
    simp only [Pi.sub_apply] at this
    linarith

/-- A continuous function on a compact space is bounded. -/
theorem exists_abs_le_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X] {F : X → ℝ}
    (hF : Continuous F) : ∃ C, 0 ≤ C ∧ ∀ x, |F x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := F) hF.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have := hC x (mem_univ _)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- The gluing lemma for two compact families of points `p (X)`, `q (Y)` at heights in `[0, 1]`:
the first left of the curve `g`, the second right of it; prescribed values `A` on the first below
the curve `g'`, `B` on the second above it. Then one smooth map with positive horizontal slope
takes the value `A` on the first family and `B` on the second. -/
theorem exists_glue_families {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {p : X → ℝ × ℝ} {q : Y → ℝ × ℝ} (hp : Continuous p)
    (hq : Continuous q) (hpI : ∀ x, (p x).2 ∈ Icc (0 : ℝ) 1) (hqI : ∀ y, (q y).2 ∈ Icc (0 : ℝ) 1)
    {A B : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) (hAp : ∀ z, 0 < fderiv ℝ A z (1, 0))
    (hBp : ∀ z, 0 < fderiv ℝ B z (1, 0)) {g g' : C(ℝ, ℝ)}
    (hg₁ : ∀ x, (p x).1 < g (p x).2) (hg₂ : ∀ y, g (q y).2 < (q y).1)
    (hv₁ : ∀ x, A (p x) < g' (p x).2) (hv₂ : ∀ y, g' (q y).2 < B (q y)) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ z, 0 < fderiv ℝ φ z (1, 0)) ∧
      (∀ x, φ (p x) = A (p x)) ∧ ∀ y, φ (q y) = B (q y) := by
  have hp1 : Continuous fun x => (p x).1 := continuous_fst.comp hp
  have hp2 : Continuous fun x => (p x).2 := continuous_snd.comp hp
  have hq1 : Continuous fun y => (q y).1 := continuous_fst.comp hq
  have hq2 : Continuous fun y => (q y).2 := continuous_snd.comp hq
  obtain ⟨η₁, hη₁, e₁⟩ := exists_margin_of_compact hp1 (g.continuous.comp hp2) hg₁
  obtain ⟨η₂, hη₂, e₂⟩ := exists_margin_of_compact (g.continuous.comp hq2) hq1 hg₂
  obtain ⟨μ₁, hμ₁, d₁⟩ := exists_margin_of_compact (hA.continuous.comp hp)
    (g'.continuous.comp hp2) hv₁
  obtain ⟨μ₂, hμ₂, d₂⟩ := exists_margin_of_compact (g'.continuous.comp hq2)
    (hB.continuous.comp hq) hv₂
  obtain ⟨U₁, hU₁0, hU₁⟩ := exists_abs_le_of_compact hp1
  obtain ⟨U₂, -, hU₂⟩ := exists_abs_le_of_compact hq1
  obtain ⟨V₁, hV₁0, hV₁⟩ := exists_abs_le_of_compact (hA.continuous.comp hp)
  obtain ⟨V₂, -, hV₂⟩ := exists_abs_le_of_compact (hB.continuous.comp hq)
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
  set M : ℝ × ℝ → ℝ := fun z => P.eval z.2 + ε * z.1 with hMdef
  set N : ℝ × ℝ → ℝ := fun z => lam * (z.1 - θ.eval z.2) with hNdef
  have hM : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M :=
    ((contDiff_polyEval P).comp contDiff_snd).add (contDiff_const.mul contDiff_fst)
  have hN : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) N :=
    contDiff_const.mul (contDiff_fst.sub ((contDiff_polyEval θ).comp contDiff_snd))
  have hMp : ∀ z, 0 < fderiv ℝ M z (1, 0) := by
    rintro ⟨x, h⟩
    have hd : HasDerivAt (fun x => M (x, h)) (ε * 1) x :=
      ((hasDerivAt_id x).const_mul ε).const_add (P.eval h)
    exact fderiv_pos_of_hasDerivAt hM hd (by linarith)
  have hNp : ∀ z, 0 < fderiv ℝ N z (1, 0) := by
    rintro ⟨x, h⟩
    have hd : HasDerivAt (fun x => N (x, h)) (lam * 1) x :=
      ((hasDerivAt_id x).sub_const (θ.eval h)).const_mul lam
    exact fderiv_pos_of_hasDerivAt hN hd (by linarith)
  have hX := contDiff_cornerMin w hA hM
  have hY := contDiff_cornerMin w hB hN
  refine ⟨fun z => cornerMax w (cornerMin w (A z) (M z)) (cornerMin w (B z) (N z)),
    contDiff_cornerMax w hX hY,
    fderiv_cornerMax_pos w hX hY (fderiv_cornerMin_pos w hA hM hAp hMp)
      (fderiv_cornerMin_pos w hB hN hBp hNp), fun x => ?_, fun y => ?_⟩
  · have hθx := abs_lt.1 (hθ _ (hpI x))
    have hPx := abs_lt.1 (hP _ (hpI x))
    have e := e₁ x
    have d := d₁ x
    have hεx := abs_le.1 (hεu _ ((hU₁ x).trans (le_max_left _ _)))
    have hvV := abs_le.1 ((hV₁ x).trans (le_max_left V₁ V₂))
    have hηle : η ≤ η₁ := min_le_left _ _
    have hμle : μ ≤ μ₁ := min_le_left _ _
    simp only [Function.comp] at e d hεx hvV
    have hXe : cornerMin w (A (p x)) (M (p x)) = A (p x) := by
      refine cornerMin_of_le hw ?_
      simp only [hMdef, hwdef]
      linarith
    have hNle : N (p x) ≤ A (p x) - w / 2 := by
      simp only [hNdef, hwdef]
      have h1 : (p x).1 - θ.eval (p x).2 ≤ -(η / 2) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
      linarith
    show cornerMax w (cornerMin w _ _) (cornerMin w _ _) = _
    rw [hXe]
    exact cornerMax_of_le hw ((cornerMin_le hw _ _).trans hNle)
  · have hθx := abs_lt.1 (hθ _ (hqI y))
    have hPx := abs_lt.1 (hP _ (hqI y))
    have e := e₂ y
    have d := d₂ y
    have hεx := abs_le.1 (hεu _ ((hU₂ y).trans (le_max_right _ _)))
    have hvV := abs_le.1 ((hV₂ y).trans (le_max_right V₁ V₂))
    have hηle : η ≤ η₂ := min_le_right _ _
    have hμle : μ ≤ μ₂ := min_le_right _ _
    simp only [Function.comp] at e d hεx hvV
    have hYe : cornerMin w (B (q y)) (N (q y)) = B (q y) := by
      refine cornerMin_of_le hw ?_
      simp only [hNdef, hwdef]
      have h1 : η / 2 ≤ (q y).1 - θ.eval (q y).2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
      linarith
    have hMle : M (q y) ≤ B (q y) - w / 2 := by
      simp only [hMdef, hwdef]
      linarith
    show cornerMax w (cornerMin w _ _) (cornerMin w _ _) = _
    rw [hYe]
    refine cornerMax_of_ge hw ?_
    have := cornerMin_le hw (A (q y)) (M (q y))
    linarith

/-- A level composite `(x, h) ↦ F (f (x, h), h)` of smooth maps is smooth. -/
theorem contDiff_levelComp {F f : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => F (f p, p.2) :=
  hF.comp (hf.prodMk contDiff_snd)

/-- A level composite of maps with positive horizontal slope has positive horizontal slope. -/
theorem fderiv_levelComp_pos {F f : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hFp : ∀ p, 0 < fderiv ℝ F p (1, 0))
    (hfp : ∀ p, 0 < fderiv ℝ f p (1, 0)) (p : ℝ × ℝ) :
    0 < fderiv ℝ (fun p : ℝ × ℝ => F (f p, p.2)) p (1, 0) := by
  obtain ⟨x, h⟩ := p
  have hd := HasDerivAt.comp x (hasDerivAt_level (differentiable_of_top hF) (f (x, h)) h)
    (hasDerivAt_level (differentiable_of_top hf) x h)
  exact fderiv_pos_of_hasDerivAt (contDiff_levelComp hF hf) hd (mul_pos (hFp _) (hfp _))

variable {Lab : Type w}

/-- Placing twice is placing by the level composite. -/
theorem image_flagMap_place {F f c : ℝ × ℝ → ℝ} (hc : ∀ p, c p = F (f p, p.2))
    (S : Set ((I → ℝ × ℝ × ℝ) × Lab)) :
    flagMap (fun p => (F (p.1, p.2.2), p.2.1, p.2.2)) ''
      (flagMap (fun p => (f (p.1, p.2.2), p.2.1, p.2.2)) '' S) =
      flagMap (fun p => (c (p.1, p.2.2), p.2.1, p.2.2)) '' S := by
  rw [image_image]
  refine image_congr fun q _ => Prod.ext (funext fun v => ?_) rfl
  show (F (f ((q.1 v).1, (q.1 v).2.2), (q.1 v).2.2), (q.1 v).2.1, (q.1 v).2.2) =
    (c ((q.1 v).1, (q.1 v).2.2), (q.1 v).2.1, (q.1 v).2.2)
  rw [hc]

/-- A placed point of `T₂` is a point of `T` when the placed flags of `T₂` are flags of `T`. -/
theorem exists_point_of_placed {T₂ T : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hsub : flagMap m '' ⋃ c, T₂.flagsOf c ⊆ ⋃ c, T.flagsOf c)
    (x : (Fin T₂.bands × I × I) ⊕ (Fin T₂.annuli × Circle × I)) :
    ∃ z, T.toFun z = m (T₂.toFun x) := by
  have hq : ((fun _ : I => T₂.toFun x), T₂.label (compOf x)) ∈ ⋃ c, T₂.flagsOf c :=
    mem_iUnion.2 ⟨_, _, const_mem_forwardPaths x, rfl⟩
  obtain ⟨c, γ, -, hγ⟩ := mem_iUnion.1 (hsub ⟨_, hq, rfl⟩)
  exact ⟨γ 0, (congrFun (congrArg Prod.fst hγ) 0).symm⟩

/-- The values along one placing, read through the inverse of another: for a tangle `T`, a
smooth `A` with positive horizontal slope with `A (P (x, h), h) = V (x, h)` on the points of `T`. -/
theorem exists_valueMap (T : RibbonTangle Lab) {P V : ℝ × ℝ → ℝ}
    (hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hPp : ∀ p, 0 < fderiv ℝ P p (1, 0)) (hVp : ∀ p, 0 < fderiv ℝ V p (1, 0)) :
    ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A ∧ (∀ p, 0 < fderiv ℝ A p (1, 0)) ∧
      ∀ x, A (P ((T.toFun x).1, (T.toFun x).2.2), (T.toFun x).2.2) =
        V ((T.toFun x).1, (T.toFun x).2.2) := by
  obtain ⟨K, hK, ⟨m, hm, hKp⟩, hKf⟩ :=
    exists_extension_on_box hP hPp (R := fstBound T + 1) (by linarith [fstBound_nonneg T])
  obtain ⟨A, hA, hAp, hAK⟩ := exists_comp_levelInverse hV hVp hK hm hKp
  refine ⟨A, hA, hAp, fun x => ?_⟩
  rw [← hKf _ _ ((abs_fst_le_fstBound T x).trans (by linarith)) (T.mem_Icc x).1 (T.mem_Icc x).2]
  exact hAK _ _

/-- The points of a tangle placed by a continuous `P`, with their heights, move continuously. -/
theorem continuous_placed (T : RibbonTangle Lab) {P : ℝ × ℝ → ℝ} (hP : Continuous P) :
    Continuous fun x => (P ((T.toFun x).1, (T.toFun x).2.2), (T.toFun x).2.2) :=
  (hP.comp (continuous_fst_height T)).prodMk
    (continuous_snd.comp (continuous_snd.comp T.toFun.continuous))

/-- Juxtaposition is associative up to isotopy. -/
theorem IsJuxtaposition.assoc {T₁ T₂ T₃ T₁₂ T₂₃ L R : RibbonTangle Lab}
    (h₁₂s : T₁₂.source = T₁.source ++ T₂.source) (h₁₂t : T₁₂.target = T₁.target ++ T₂.target)
    (h₂₃s : T₂₃.source = T₂.source ++ T₃.source) (h₂₃t : T₂₃.target = T₂.target ++ T₃.target)
    (hLs : L.source = T₁.source ++ T₂.source ++ T₃.source)
    (hLt : L.target = T₁.target ++ T₂.target ++ T₃.target)
    (hRs : R.source = T₁.source ++ T₂.source ++ T₃.source)
    (hRt : R.target = T₁.target ++ T₂.target ++ T₃.target)
    (h₁₂ : T₁.IsJuxtaposition T₂ T₁₂) (hL : T₁₂.IsJuxtaposition T₃ L)
    (h₂₃ : T₂.IsJuxtaposition T₃ T₂₃) (hR : T₁.IsJuxtaposition T₂₃ R) : L.Isotopic R := by
  obtain ⟨f₁, f₂, g₁₂, hf₁, hf₂, hp₁, hp₂, hs₁, hs₂, hA₁₂⟩ := h₁₂
  obtain ⟨F₁₂, F₃, gL, hF₁₂, hF₃, hP₁₂, hP₃, hsL₁, hsL₂, hAL⟩ := hL
  obtain ⟨k₂, k₃, g₂₃, hk₂, hk₃, hq₂, hq₃, hs₂₃, hs₃₂, hA₂₃⟩ := h₂₃
  obtain ⟨G₁, G₂₃, gR, hG₁, hG₂₃, hQ₁, hQ₂₃, hsR₁, hsR₂, hAR⟩ := hR
  set a₁ : ℝ × ℝ → ℝ := fun p => F₁₂ (f₁ p, p.2) with ha₁
  set a₂ : ℝ × ℝ → ℝ := fun p => F₁₂ (f₂ p, p.2) with ha₂
  set b₂ : ℝ × ℝ → ℝ := fun p => G₂₃ (k₂ p, p.2) with hb₂
  set b₃ : ℝ × ℝ → ℝ := fun p => G₂₃ (k₃ p, p.2) with hb₃
  have ha₁c := contDiff_levelComp hF₁₂ hf₁
  have ha₂c := contDiff_levelComp hF₁₂ hf₂
  have hb₂c := contDiff_levelComp hG₂₃ hk₂
  have hb₃c := contDiff_levelComp hG₂₃ hk₃
  have ha₁p := fderiv_levelComp_pos hF₁₂ hf₁ hP₁₂ hp₁
  have ha₂p := fderiv_levelComp_pos hF₁₂ hf₂ hP₁₂ hp₂
  have hb₂p := fderiv_levelComp_pos hG₂₃ hk₂ hQ₂₃ hq₂
  have hb₃p := fderiv_levelComp_pos hG₂₃ hk₃ hQ₂₃ hq₃
  have hLG : L.IsAssembledFrom (((flagMap (fun p => (a₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₁.flagsOf c) ∪ (flagMap (fun p => (a₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₂.flagsOf c)) ∪ (flagMap (fun p => (F₃ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₃.flagsOf c)) := by
    have := IsAssembledFrom.trans_union hA₁₂ hAL
    rwa [image_union, image_flagMap_place (F := F₁₂) (f := f₁) (c := a₁) (fun _ => rfl),
      image_flagMap_place (F := F₁₂) (f := f₂) (c := a₂) (fun _ => rfl)] at this
  have hRG : R.IsAssembledFrom (((flagMap (fun p => (b₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₂.flagsOf c) ∪ (flagMap (fun p => (b₃ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₃.flagsOf c)) ∪ (flagMap (fun p => (G₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₁.flagsOf c)) := by
    rw [union_comm] at hAR
    have := IsAssembledFrom.trans_union hA₂₃ hAR
    rwa [image_union, image_flagMap_place (F := G₂₃) (f := k₂) (c := b₂) (fun _ => rfl),
      image_flagMap_place (F := G₂₃) (f := k₃) (c := b₃) (fun _ => rfl)] at this
  have pt₁₂ : ∀ x, ∃ z, T₁₂.toFun z = (f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2),
      (T₁.toFun x).2.1, (T₁.toFun x).2.2) :=
    exists_point_of_placed fun q hq => hA₁₂.1 (Or.inl hq)
  have pt₂₁₂ : ∀ x, ∃ z, T₁₂.toFun z = (f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2),
      (T₂.toFun x).2.1, (T₂.toFun x).2.2) :=
    exists_point_of_placed fun q hq => hA₁₂.1 (Or.inr hq)
  have pt₂₂₃ : ∀ x, ∃ z, T₂₃.toFun z = (k₂ ((T₂.toFun x).1, (T₂.toFun x).2.2),
      (T₂.toFun x).2.1, (T₂.toFun x).2.2) :=
    exists_point_of_placed fun q hq => hA₂₃.1 (Or.inl hq)
  have pt₃₂₃ : ∀ x, ∃ z, T₂₃.toFun z = (k₃ ((T₃.toFun x).1, (T₃.toFun x).2.2),
      (T₃.toFun x).2.1, (T₃.toFun x).2.2) :=
    exists_point_of_placed fun q hq => hA₂₃.1 (Or.inr hq)
  obtain ⟨A₁, hA₁, hA₁p, hA₁e⟩ := exists_valueMap T₁ hG₁ ha₁c hQ₁ ha₁p
  obtain ⟨A₂, hA₂, hA₂p, hA₂e⟩ := exists_valueMap T₂ hb₂c ha₂c hb₂p ha₂p
  obtain ⟨A₃, hA₃, hA₃p, hA₃e⟩ := exists_valueMap T₃ hb₃c hF₃ hb₃p hP₃
  set γ : C(ℝ, ℝ) := ⟨fun h => G₂₃ (g₂₃ h, h),
    hG₂₃.continuous.comp (g₂₃.continuous.prodMk continuous_id)⟩ with hγdef
  obtain ⟨B, hB, hBp, hB₂, hB₃⟩ := exists_glue_families (g := γ) (g' := gL)
    (continuous_placed T₂ hb₂c.continuous) (continuous_placed T₃ hb₃c.continuous)
    (fun x => T₂.mem_Icc x) (fun x => T₃.mem_Icc x) hA₂ hA₃ hA₂p hA₃p
    (fun x => (strictMono_level hG₂₃ hQ₂₃ _) (hs₂₃ x))
    (fun x => (strictMono_level hG₂₃ hQ₂₃ _) (hs₃₂ x))
    (fun x => by
      obtain ⟨z, hz⟩ := pt₂₁₂ x
      have := hsL₁ z
      rw [hz] at this
      show A₂ (b₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2) < gL (T₂.toFun x).2.2
      rw [hA₂e x]
      exact this)
    (fun x => by
      show gL (T₃.toFun x).2.2 < A₃ (b₃ ((T₃.toFun x).1, (T₃.toFun x).2.2), (T₃.toFun x).2.2)
      rw [hA₃e x]
      exact hsL₂ x)
  set g' : C(ℝ, ℝ) := ⟨fun h => min (F₁₂ (g₁₂ h, h)) (gL h),
    (hF₁₂.continuous.comp (g₁₂.continuous.prodMk continuous_id)).min gL.continuous⟩ with hg'def
  obtain ⟨φ, hφ, hφp, e₁, e₂₃⟩ := exists_glue_families (g := gR) (g' := g')
    (Y := ((Fin T₂.bands × I × I) ⊕ (Fin T₂.annuli × Circle × I)) ⊕
      ((Fin T₃.bands × I × I) ⊕ (Fin T₃.annuli × Circle × I)))
    (q := Sum.elim (fun x => (b₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2))
      (fun x => (b₃ ((T₃.toFun x).1, (T₃.toFun x).2.2), (T₃.toFun x).2.2)))
    (continuous_placed T₁ hG₁.continuous)
    (continuous_sumElim.2 ⟨continuous_placed T₂ hb₂c.continuous,
      continuous_placed T₃ hb₃c.continuous⟩)
    (fun x => T₁.mem_Icc x) (fun y => by rcases y with x | x; exacts [T₂.mem_Icc x, T₃.mem_Icc x])
    hA₁ hB hA₁p hBp hsR₁
    (fun y => by
      rcases y with x | x
      · obtain ⟨z, hz⟩ := pt₂₂₃ x
        have := hsR₂ z
        rw [hz] at this
        exact this
      · obtain ⟨z, hz⟩ := pt₃₂₃ x
        have := hsR₂ z
        rw [hz] at this
        exact this)
    (fun x => by
      show A₁ (G₁ ((T₁.toFun x).1, (T₁.toFun x).2.2), (T₁.toFun x).2.2) <
        min (F₁₂ (g₁₂ (T₁.toFun x).2.2, (T₁.toFun x).2.2)) (gL (T₁.toFun x).2.2)
      rw [hA₁e x]
      obtain ⟨z, hz⟩ := pt₁₂ x
      have h2 := hsL₁ z
      rw [hz] at h2
      exact lt_min ((strictMono_level hF₁₂ hP₁₂ _) (hs₁ x)) h2)
    (fun y => by
      rcases y with x | x
      · show min (F₁₂ (g₁₂ (T₂.toFun x).2.2, (T₂.toFun x).2.2)) (gL (T₂.toFun x).2.2) <
          B (b₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2)
        rw [hB₂ x]
        show _ < A₂ (b₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2)
        rw [hA₂e x]
        exact (min_le_left _ _).trans_lt ((strictMono_level hF₁₂ hP₁₂ _) (hs₂ x))
      · show min (F₁₂ (g₁₂ (T₃.toFun x).2.2, (T₃.toFun x).2.2)) (gL (T₃.toFun x).2.2) <
          B (b₃ ((T₃.toFun x).1, (T₃.toFun x).2.2), (T₃.toFun x).2.2)
        rw [hB₃ x]
        show _ < A₃ (b₃ ((T₃.toFun x).1, (T₃.toFun x).2.2), (T₃.toFun x).2.2)
        rw [hA₃e x]
        exact (min_le_right _ _).trans_lt (hsL₂ x))
  have e₁' : ∀ x, φ (G₁ ((T₁.toFun x).1, (T₁.toFun x).2.2), (T₁.toFun x).2.2) =
      a₁ ((T₁.toFun x).1, (T₁.toFun x).2.2) := fun x => (e₁ x).trans (hA₁e x)
  have e₂' : ∀ x, φ (b₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2) =
      a₂ ((T₂.toFun x).1, (T₂.toFun x).2.2) := fun x =>
    ((e₂₃ (.inl x)).trans (hB₂ x)).trans (hA₂e x)
  have e₃' : ∀ x, φ (b₃ ((T₃.toFun x).1, (T₃.toFun x).2.2), (T₃.toFun x).2.2) =
      F₃ ((T₃.toFun x).1, (T₃.toFun x).2.2) := fun x =>
    ((e₂₃ (.inr x)).trans (hB₃ x)).trans (hA₃e x)
  refine isotopic_symm (isotopic_of_isAssembledFrom_image hφ hφp hRG ?_
    (hLs.trans hRs.symm) (hLt.trans hRt.symm))
  rw [image_union, image_union, image_flagMap_comp e₁', image_flagMap_comp e₂',
    image_flagMap_comp e₃']
  have hset : ∀ S₁ S₂ S₃ : Set ((I → ℝ × ℝ × ℝ) × Lab), (S₂ ∪ S₃) ∪ S₁ = (S₁ ∪ S₂) ∪ S₃ :=
    fun S₁ S₂ S₃ => by
      ext z
      simp only [mem_union]
      tauto
  rw [hset]
  exact hLG

end TangleStacking
