/-
The diagrams of Honda, Kazez and Matić for an abstract open book are contact diagrams.
-/
import Canon.Lemmas.StatementNotions.ContactElement.BookTurn
import Canon.Lemmas.StatementNotions.ContactElement.PageEnds
import Canon.Lemmas.StatementNotions.ContactElement.PageStrips

/-!
# Diagrams of abstract open books are contact diagrams

The diagram that Honda, Kazez and Matić attach to an abstract open book and a basis of arcs is a
contact diagram of the structure that the book supports.

## Main results

* `StatementNotions.AbstractOpenBook.IsDiagram.isContactDiagram`
* `StatementNotions.AbstractOpenBook.IsContactElement.isContactElement`
-/

open Set Function Topology FloerAnalysis HeegaardFloer
open scoped Manifold unitInterval ContDiff DirectSum

noncomputable section

namespace StatementNotions.AbstractOpenBook

variable {B : AbstractOpenBook}

/-- The quotient map is injective on every page but the last. -/
theorem eq_of_apply_eq {M : Type*} {q : B.Page × I → M}
    (hB : ∀ y y', q y = q y' ↔ Relation.EqvGen B.Glues y y') {x x' : B.Page}
    {t t' : I} (ht : t ≠ 1) (ht' : t' ≠ 1) (h : q (x, t) = q (x', t')) : x = x' := by
  classical
  let Φ : B.Page × I → B.Page := fun y => if y.2 = 1 then B.monodromy y.1 else y.1
  have hΦ : ∀ y y', Relation.EqvGen B.Glues y y' → Φ y = Φ y' := fun y y' h => by
    induction h with
    | rel _ _ h =>
      cases h with
      | monodromy x => simp [Φ]
      | boundary x hx t t' =>
        have := B.monodromy_apply x hx
        simp only [Φ]
        split_ifs <;> simp [this]
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  simpa [Φ, ht, ht'] using hΦ _ _ ((hB _ _).1 h)

/-- The upper half of the circle. -/
theorem sin_nonneg_iff (t : I) :
    0 ≤ Real.sin (2 * Real.pi * t) ↔ (t : ℝ) ≤ 1 / 2 ∨ t = 1 := by
  have hp := Real.pi_pos
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! h'
    have h1 : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => h'.2 (Subtype.ext h)
    have h2 := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * t - Real.pi) (by nlinarith)
      (by nlinarith)
    rw [Real.sin_sub_pi] at h2
    linarith
  · rintro (h | rfl)
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := t.2.1; positivity) (by nlinarith)
    · simp

/-- The lower half of the circle. -/
theorem sin_nonpos_iff (t : I) :
    Real.sin (2 * Real.pi * t) ≤ 0 ↔ 1 / 2 ≤ (t : ℝ) ∨ t = 0 := by
  have h := sin_nonneg_iff (unitInterval.symm t)
  rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Real.sin_two_pi_sub, neg_nonneg] at h
  rw [h, unitInterval.symm_eq_one]
  exact or_congr_left ⟨fun h => by linarith, fun h => by linarith⟩

section Halves

variable {M : Type*} {q : B.Page × I → M}

/-- The half `S × [0, 1/2]` consists of the binding `K` and the pages of angles in `[0, π]`. -/
theorem upperHalf_eq (hq : Surjective q) (hB : ∀ y y', q y = q y' ↔ Relation.EqvGen B.Glues y y')
    {K : Set M} {ρ : M → ℂ} (hK : ∀ x t, q (x, t) ∈ K ↔ x ∈ (𝓡∂ 2).boundary B.Page)
    (hρ : ∀ x ∈ (𝓡∂ 2).interior B.Page, ∀ t : I, ρ (q (x, t)) = Circle.exp (2 * Real.pi * t)) :
    {x | x ∈ K ∨ 0 ≤ (ρ x).im} = q '' {y | (y.2 : ℝ) ≤ 1 / 2} := by
  have him : ∀ y ∈ (𝓡∂ 2).interior B.Page, ∀ t : I,
      (ρ (q (y, t))).im = Real.sin (2 * Real.pi * t) := fun y hy t => by
    rw [hρ y hy, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  apply Subset.antisymm
  · rintro w hw
    obtain ⟨⟨y, t⟩, rfl⟩ := hq w
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint y with hy | hy
    · rw [mem_ofPred_eq, hK, him y hy, sin_nonneg_iff, ← notMem_compl_iff,
        ModelWithCorners.compl_boundary] at hw
      rcases hw.resolve_left (not_not_intro hy) with h | rfl
      · exact ⟨(y, t), h, rfl⟩
      · exact ⟨(B.monodromy y, 0), by simp, ((hB _ _).2 (.rel _ _ (.monodromy y))).symm⟩
    · exact ⟨(y, 0), by simp, (hB _ _).2 (.rel _ _ (.boundary y hy _ _))⟩
  · rintro _ ⟨⟨y, t⟩, ht, rfl⟩
    exact ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint y).symm.imp (hK y t).2
      fun hy => (him y hy t).ge.trans' ((sin_nonneg_iff t).2 (.inl ht))

/-- The half `S × [1/2, 1]` consists of the binding `K` and the pages of angles in `[π, 2π]`. -/
theorem lowerHalf_eq (hq : Surjective q) (hB : ∀ y y', q y = q y' ↔ Relation.EqvGen B.Glues y y')
    {K : Set M} {ρ : M → ℂ} (hK : ∀ x t, q (x, t) ∈ K ↔ x ∈ (𝓡∂ 2).boundary B.Page)
    (hρ : ∀ x ∈ (𝓡∂ 2).interior B.Page, ∀ t : I, ρ (q (x, t)) = Circle.exp (2 * Real.pi * t)) :
    {x | x ∈ K ∨ (ρ x).im ≤ 0} = q '' {y | 1 / 2 ≤ (y.2 : ℝ)} := by
  have him : ∀ y ∈ (𝓡∂ 2).interior B.Page, ∀ t : I,
      (ρ (q (y, t))).im = Real.sin (2 * Real.pi * t) := fun y hy t => by
    rw [hρ y hy, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  apply Subset.antisymm
  · rintro w hw
    obtain ⟨⟨y, t⟩, rfl⟩ := hq w
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint y with hy | hy
    · rw [mem_ofPred_eq, hK, him y hy, sin_nonpos_iff, ← notMem_compl_iff,
        ModelWithCorners.compl_boundary] at hw
      rcases hw.resolve_left (not_not_intro hy) with h | rfl
      · exact ⟨(y, t), h, rfl⟩
      · obtain ⟨y, rfl⟩ := B.monodromy.surjective y
        exact ⟨(y, 1), by norm_num, (hB _ _).2 (.rel _ _ (.monodromy y))⟩
    · exact ⟨(y, 1), by norm_num, (hB _ _).2 (.rel _ _ (.boundary y hy _ _))⟩
  · rintro _ ⟨⟨y, t⟩, ht, rfl⟩
    exact ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint y).symm.imp (hK y t).2
      fun hy => (him y hy t).le.trans ((sin_nonpos_iff t).2 (.inl ht))

variable {K : M → M} {m : I}

/-- A set in the middle page and its half turn back. -/
theorem turnedBack_eq (hm : (m : ℝ) = 1 / 2) (hK : Injective K) (h0 : ∀ y, K (q (y, 0)) = q (y, m))
    (A : Set B.Page) : (fun y => q (y, m)) '' A ∪ K ⁻¹' ((fun y => q (y, m)) '' A) =
      q '' {y | y.1 ∈ A ∧ (y.2 = 0 ∨ (y.2 : ℝ) = 1 / 2)} := by
  apply Subset.antisymm
  · rintro w (⟨y, hy, rfl⟩ | ⟨y, hy, hw⟩)
    · exact ⟨(y, m), ⟨hy, Or.inr hm⟩, rfl⟩
    · exact ⟨(y, 0), ⟨hy, Or.inl rfl⟩, hK ((h0 y).trans hw)⟩
  · rintro _ ⟨⟨y, t⟩, ⟨hy, rfl | ht⟩, rfl⟩
    · exact Or.inr ⟨y, hy, (h0 y).symm⟩
    · exact Or.inl ⟨y, hy, congrArg (fun t => q (y, t)) (Subtype.ext (hm.trans ht.symm))⟩

/-- A set in the middle page and its half turn. -/
theorem turned_eq (hm : (m : ℝ) = 1 / 2) (h1 : ∀ y, K (q (y, m)) = q (y, 1)) (A : Set B.Page) :
    (fun y => q (y, m)) '' A ∪ K '' ((fun y => q (y, m)) '' A) =
      q '' {y | y.1 ∈ A ∧ ((y.2 : ℝ) = 1 / 2 ∨ y.2 = 1)} := by
  apply Subset.antisymm
  · rintro _ (⟨y, hy, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact ⟨(y, m), ⟨hy, Or.inl hm⟩, rfl⟩
    · exact ⟨(y, 1), ⟨hy, Or.inr rfl⟩, (h1 y).symm⟩
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht | rfl⟩, rfl⟩
    · exact Or.inl ⟨y, hy, congrArg (fun t => q (y, t)) (Subtype.ext (hm.trans ht.symm))⟩
    · exact Or.inr ⟨_, ⟨y, hy, rfl⟩, h1 y⟩

end Halves

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The diagrams of Honda, Kazez and Matić are contact diagrams.** -/
theorem IsDiagram.isContactDiagram {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : HeegaardFloer.AnalyticDiagram (-o)}
    {x : D.Generator} (h : B.IsDiagram o α D x) : HeegaardFloer.IsContactDiagram o α D x := by
  obtain ⟨q, a, b, R, p, ⟨hq, hB, hqs, hqi, hqo, n, L, ρ, hLρ, hL, hρ⟩, ⟨hdisc, N, f, hdj, hN⟩,
    hup, hlo, hupc, hloc, hz, hp, hx⟩ := h
  obtain ⟨H, hH, hHq⟩ := B.exists_isPageTurn hq hB hL hρ
  have hcol : ∀ y ∈ (𝓡∂ 2).boundary B.Page, ∀ t t', q (y, t) = q (y, t') := fun y hy t t' =>
    (hB _ _).2 (.rel _ _ (.boundary y hy t t'))
  -- the middle page
  obtain ⟨m, hm⟩ : ∃ m : I, (m : ℝ) = 1 / 2 := ⟨⟨1 / 2, by constructor <;> norm_num⟩, rfl⟩
  have hm1 : m ≠ 1 := fun h => by norm_num [h] at hm
  let e : B.Page → M := fun x => q (x, m)
  have he : IsEmbedding e := ((hq.continuous.comp (by fun_prop)).isClosedEmbedding
    fun x y h => eq_of_apply_eq hB hm1 hm1 h).isEmbedding
  have hslice : ∀ A : Set B.Page, q '' {y | y.1 ∈ A ∧ (y.2 : ℝ) = 1 / 2} = e '' A := fun A => by
    apply Subset.antisymm
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      exact ⟨y, hy, congrArg (fun t => q (y, t)) (Subtype.ext (hm.trans ht.symm))⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(y, m), ⟨hy, hm⟩, rfl⟩
  have hpage : ∀ y, e y ∈ {m | ρ m = -1} \ ⋃ i, range (L i) ↔ y ∈ (𝓡∂ 2).interior B.Page := by
    intro y
    rw [← ModelWithCorners.compl_boundary, mem_sdiff, hL, mem_compl_iff]
    refine and_iff_right_of_imp fun hy => ?_
    rw [← mem_compl_iff, ModelWithCorners.compl_boundary] at hy
    refine (hρ y hy m).trans ?_
    rw [hm, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [hslice] at hz
  obtain ⟨z, hz, hze⟩ := hz
  have hG : ∀ i, ∃ G : ℝ × ℝ → B.Page, ContinuousOn G (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      InjOn G (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      MapsTo G (Ioo 0 1 ×ˢ Icc (-1) 1) ((𝓡∂ 2).interior B.Page) ∧
      G '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ range (N i) ∧
      HeegaardFloer.IsContactDiagram.RunsWith L (fun u => e (G (1, u))) ∧
      HeegaardFloer.IsContactDiagram.RunsWith L (fun u => e (G (0, -u))) ∧
      (fun s => G (s, 0)) '' Icc 0 1 = a i ∧ (fun s => G (s, 2 * s - 1)) '' Icc 0 1 = b i ∧
      a i ∩ b i = {G (1 / 2, 0)} ∧ z ∉ G '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun i => by
    obtain ⟨hNs, hNi, hNo, hNb, hfs, hfI, hf0, hf1, ⟨c, hc, hfc, hfu⟩, ha, hb, hR⟩ := hN i
    obtain ⟨G, hGc, hGi, hGo, hGe, hGa, hGb, hGx, hGz⟩ :=
      exists_page_strip hNs.continuous hNi (hfs.differentiable (by simp)) hfI hf0 hf1 hfc hfu hc
        (z := z) fun h => hz.2 (mem_iUnion.2 ⟨i, hR ▸ h⟩)
    obtain ⟨⟨j, φ, hφ, hφL⟩, k, ψ, hψ, hψL⟩ :=
      exists_strictMonoOn_and_strictAntiOn hqs hqi hqo hLρ hL hρ hNs hNo hNb
    refine ⟨G, hGc, hGi, fun y hy => ?_, ?_, ?_, ?_, hGa.trans ha.symm, hGb.trans hb.symm,
      by rw [ha, hb, hGx], hGz⟩
    · obtain ⟨p, hp0, hp1, hp⟩ := hGo y hy
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, hp, hNb]
      exact not_or.2 ⟨hp0, hp1⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases hy.1.1.eq_or_lt with h0 | h0
      · obtain ⟨g, -, hgG⟩ := hGe 0 (Or.inl rfl)
        exact ⟨_, (hgG y.2 hy.2).symm.trans (congrArg G (Prod.ext h0 rfl))⟩
      rcases hy.1.2.eq_or_lt with h1 | h1
      · obtain ⟨g, -, hgG⟩ := hGe 1 (Or.inr rfl)
        exact ⟨_, (hgG y.2 hy.2).symm.trans (congrArg G (Prod.ext h1.symm rfl))⟩
      · obtain ⟨p, -, -, hp⟩ := hGo y ⟨⟨h0, h1⟩, hy.2⟩
        exact ⟨p, hp.symm⟩
    · obtain ⟨g, hg, hgG⟩ := hGe 1 (Or.inr rfl)
      exact ⟨j, fun u => φ (g u), fun u hu v hv h => hφ (g u).2 (g v).2 (hg hu hv h), fun u hu =>
        (congrArg e (hgG u hu)).trans ((hcol _ ((hNb _).2 (Or.inr rfl)) m 0).trans (hφL _))⟩
    · obtain ⟨g, hg, hgG⟩ := hGe 0 (Or.inl rfl)
      exact ⟨k, fun u => ψ (g (-u)), fun u hu v hv h => hψ (g _).2 (g _).2
        (hg ⟨by linarith [hv.2], by linarith [hv.1]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩
          (neg_lt_neg h)), fun u hu =>
        (congrArg e (hgG (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)).trans
          ((hcol _ ((hNb _).2 (Or.inl rfl)) m 0).trans (hψL _))⟩
  choose G hGc hGi hGo hGN hG1 hG0 hGa hGb hGx hGz using hG
  have harc : ∀ i, HeegaardFloer.IsContactDiagram.arc (e ∘ G i) = e '' a i := fun i => by
    rw [← hGa, image_image]
    rfl
  have hpush : ∀ i, HeegaardFloer.IsContactDiagram.push (e ∘ G i) = e '' b i := fun i => by
    rw [← hGb, image_image]
    rfl
  have hor : ∀ y : B.Page, y ∈ (𝓡∂ 2).interior B.Page ∨ y ∈ (𝓡∂ 2).boundary B.Page := fun y =>
    (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint y
  have him : ∀ y ∈ (𝓡∂ 2).interior B.Page, ∀ t : I,
      (ρ (q (y, t))).im = Real.sin (2 * Real.pi * t) := fun y hy t => by
    rw [hρ y hy, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine ⟨n, L, ρ, hLρ, hup.trans (upperHalf_eq hq.surjective hB hL hρ).symm,
    hlo.trans (lowerHalf_eq hq.surjective hB hL hρ).symm, H, fun i => e ∘ G i, p, hH,
    ⟨fun i => ⟨?_, ?_, ?_, hG1 i, hG0 i⟩, fun i j hij => ?_, ?_⟩, fun i => ?_, fun i => ?_, ?_,
    fun i => ?_, hx⟩
  · exact he.continuous.comp_continuousOn (hGc i)
  · exact he.injective.comp_injOn (hGi i)
  · rintro _ ⟨y, hy, rfl⟩
    exact (hpage _).2 (hGo i hy)
  · simp only [image_comp]
    exact (disjoint_image_iff he.injective).2 ((hdj hij).mono (hGN i) (hGN j))
  · have hP : ({m | ρ m = -1} \ ⋃ i, range (L i)) = e '' (𝓡∂ 2).interior B.Page := by
      apply Subset.antisymm
      · rintro w hw
        obtain ⟨⟨y, t⟩, rfl⟩ := hq.surjective w
        have hy := (hor y).resolve_right fun hy => hw.2 ((hL y t).2 hy)
        have h2 : (ρ (q (y, t))).im = 0 := by rw [show ρ (q (y, t)) = -1 from hw.1]; simp
        rw [him y hy] at h2
        have h3 := hw.1
        rw [mem_ofPred_eq, hρ y hy] at h3
        refine ⟨y, hy, congrArg (fun t => q (y, t)) (Subtype.ext (hm.trans ?_))⟩
        rcases (sin_nonneg_iff t).1 h2.ge with h4 | rfl
        · rcases (sin_nonpos_iff t).1 h2.le with h5 | rfl
          · exact le_antisymm h5 h4
          · norm_num at h3
        · norm_num at h3
      · rintro _ ⟨y, hy, rfl⟩
        exact (hpage y).2 hy
    have hA : (({m | ρ m = -1} \ ⋃ i, range (L i)) \
        ⋃ i, HeegaardFloer.IsContactDiagram.arc (e ∘ G i)) =
        e '' ((𝓡∂ 2).interior B.Page \ ⋃ i, a i) := by
      rw [image_sdiff he.injective, image_iUnion, hP, iUnion_congr harc]
    exact hdisc.map fun h => (Homeomorph.setCongr hA).trans ((he.homeomorphImage _).symm.trans h)
  · rw [harc, hupc]
    exact (turnedBack_eq hm (H Real.pi).injective
      (fun y => hHq y 0 m (by rw [hm]; norm_num)) (a i)).symm
  · rw [hpush, hloc]
    exact (turned_eq hm (fun y => hHq y m 1 (by rw [hm]; norm_num)) (b i)).symm
  · rw [← hze]
    refine ⟨(hpage z).2 hz.1, fun h => ?_⟩
    obtain ⟨i, y, hy, hyz⟩ := mem_iUnion.1 h
    exact hGz i ⟨y, hy, he.injective hyz⟩
  · have := hp i
    rwa [hslice, hGx, image_singleton] at this

/-- **The elements of Honda, Kazez and Matić are contact elements.** -/
theorem IsContactElement.isContactElement {X : BasedThreeManifold}
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {c : ⨁ s, FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat s}
    (h : AbstractOpenBook.IsContactElement X α c) : StatementNotions.IsContactElement X α c := by
  obtain ⟨B, s, n, x, h, hx, hh, rfl⟩ := h
  exact ⟨s, n, x, h, hx.isContactDiagram, hh, rfl⟩

end StatementNotions.AbstractOpenBook
