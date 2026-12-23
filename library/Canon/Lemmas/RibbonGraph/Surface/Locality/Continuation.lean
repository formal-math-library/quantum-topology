/-
Values along moving diagrams, for the locality of skein categories in Cooke, Excision of skein
categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.LocalConstancy
import Canon.Lemmas.RibbonGraph.Surface.IsotopyMotion

/-!
# Values along moving diagrams

A smooth family of maps that carries a diagram through diagrams is, near each time, the motion
of the diagram at that time by a family that starts at the identity. So the value of a list of
regular levels of one stage is that of the stages nearby, and on the interval of times it is
constant as soon as each stage has one value, or one list stays regular throughout.

## Main statements

* `RibbonGraphB.SkeinSystem.HasValue.eventually_of_stages`
* `RibbonGraphB.SkeinSystem.HasValue.eq_of_family`
* `RibbonGraphB.SkeinSystem.HasValue.eq_of_family_of_list`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {P : Opens M → Prop}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

namespace SkeinSystem

variable (Ψ : SkeinSystem k θ E P) (hP : IsFineBasisOn U P)

/-- Values only depend on the figure. -/
theorem HasValue.congr {S D : SurfaceDiagram U A B} {l : List (Opens M × ℝ)}
    {v : Ψ.base hP A ⟶ Ψ.base hP B} (hv : Ψ.HasValue hP S l v) (e : D.figure = S.figure) :
    Ψ.HasValue hP D l v :=
  (hv.eventually_of_family isOpen_univ (subset_univ _) (G := fun _ y => y) (a := 0)
    contMDiffOn_snd (fun _ _ => rfl)
    fun _ _ _ => Eventually.of_forall fun _ _ => rfl).self_of_nhds D
      (e.trans (SurfaceFigure.mapSpace_id _).symm)

/-- The value of a list at one stage of a moving diagram is its value at the stages nearby. -/
theorem HasValue.eventually_of_stages {S Dₐ : SurfaceDiagram U A B} {F : ℝ → M × ℝ → M × ℝ}
    {a : ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2))
    (hface : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, F t x = x)
    (hinj : InjOn (F a) S.support) (ha : Dₐ.figure = S.figure.mapSpace (F a))
    {l : List (Opens M × ℝ)} {v : Ψ.base hP A ⟶ Ψ.base hP B} (hv : Ψ.HasValue hP Dₐ l v) :
    ∀ᶠ t in 𝓝 a, ∀ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (F t) →
      Ψ.HasValue hP D l v := by
  obtain ⟨Dom, G, hG, hDom, hfix⟩ := S.exists_follows isOpen_univ (subset_univ _)
    hF.contMDiffOn hinj ha hface
  have hsupp : Dₐ.support = F a '' S.support := by
    rw [Dₐ.support_eq_figure, ha, SurfaceFigure.points_mapSpace, ← S.support_eq_figure]
  obtain ⟨Q, V, hQ, hV, haQ, hSV, hQV⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
    Dₐ.isCompact_support hG.isOpen fun z hz => by
      obtain ⟨h1, h2⟩ := hz
      obtain rfl : z.1 = a := h1
      rw [hsupp] at h2
      obtain ⟨x, hx, e⟩ := h2
      have := hDom x hx
      rwa [e] at this
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hQ a (haQ rfl)
  -- the times, brought into the domain of the following family
  let χ : ContDiffBump a := ⟨η / 4, η / 2, by linarith, by linarith⟩
  set σ : ℝ → ℝ := fun t => a + χ t * (t - a) with hσ
  have hσQ : ∀ t, σ t ∈ Q := fun t => hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [hσ, add_sub_cancel_left, abs_mul, abs_of_nonneg χ.nonneg]
    rcases lt_or_ge (|t - a|) (η / 2) with h | h
    · exact ((mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans_lt h).trans (half_lt_self hη)
    · rw [χ.zero_of_le_dist (by rwa [Real.dist_eq]), zero_mul]
      exact hη)
  have hσd : ContDiff ℝ ∞ σ :=
    contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G (σ z.1) z.2) (univ ×ˢ V) :=
    hG.contMDiffOn.comp ((hσd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun z hz => hQV ⟨hσQ z.1, hz.2⟩
  have hσa : σ a = a := by simp [hσ]
  have hGa : ∀ y ∈ V, G (σ a) y = y := fun y hy => by
    rw [hσa]
    exact hG.apply_self y (hQV ⟨haQ rfl, hy⟩)
  filter_upwards [hv.eventually_of_family (G := fun t y => G (σ t) y) (a := a) hV hSV hsm hGa
    fun top c hc => (hfix top c hc).mono fun y hy t => hy (σ t), χ.eventuallyEq_one]
    with t ht ht' D hD
  have hσt : σ t = t := by
    have ht'' : χ t = 1 := ht'
    simp [hσ, ht'']
  refine ht D ?_
  simp only [hσt]
  rw [hG.mapSpace_eq S ha fun x hx => hQV ⟨hσt ▸ hσQ t, hSV (hsupp ▸ mem_image_of_mem _ hx)⟩]
  exact hD

/-- **Values are constant along a moving diagram** whose stages have one value each. -/
theorem HasValue.eq_of_family {S D₀ D₁ : SurfaceDiagram U A B} {F : ℝ → M × ℝ → M × ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2))
    (hface : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, F t x = x)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) S.support ∧
      ∃ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (F t))
    (h₀ : D₀.figure = S.figure.mapSpace (F 0)) (h₁ : D₁.figure = S.figure.mapSpace (F 1))
    (hlist : ∀ t ∈ Icc (0 : ℝ) 1, ∀ D : SurfaceDiagram U A B,
      D.figure = S.figure.mapSpace (F t) → ∃ l, D.IsSlabList P D.IsRegularLevel 0 l 1)
    (huniq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ D : SurfaceDiagram U A B,
      D.figure = S.figure.mapSpace (F t) → ∀ l l' v v', Ψ.HasValue hP D l v →
        Ψ.HasValue hP D l' v' → v = v')
    {l₀ l₁ : List (Opens M × ℝ)} {v₀ v₁ : Ψ.base hP A ⟶ Ψ.base hP B}
    (hv₀ : Ψ.HasValue hP D₀ l₀ v₀) (hv₁ : Ψ.HasValue hP D₁ l₁ v₁) : v₀ = v₁ := by
  choose D hD using fun t : Icc (0 : ℝ) 1 => (hS t t.2).2
  choose l hl using fun t : Icc (0 : ℝ) 1 => hlist t t.2 (D t) (hD t)
  choose f hf using fun t : Icc (0 : ℝ) 1 => Ψ.exists_hasValue hP (hl t)
  have hconst : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
    have h := HasValue.eventually_of_stages Ψ hP hF hface (hS a a.2).1 (hD a) (hf a)
    filter_upwards [(continuous_subtype_val.tendsto a).eventually h] with t ht
    exact huniq t t.2 _ (hD t) _ _ _ _ (hf t) (ht _ (hD t))
  calc v₀ = f ⟨0, le_rfl, zero_le_one⟩ :=
        huniq 0 ⟨le_rfl, zero_le_one⟩ _ h₀ _ _ _ _ hv₀
          ((hf ⟨0, le_rfl, zero_le_one⟩).congr Ψ hP (h₀.trans (hD ⟨0, le_rfl, zero_le_one⟩).symm))
    _ = f ⟨1, zero_le_one, le_rfl⟩ := hconst.apply_eq_of_preconnectedSpace _ _
    _ = v₁ := (huniq 1 ⟨zero_le_one, le_rfl⟩ _ h₁ _ _ _ _ hv₁
          ((hf ⟨1, zero_le_one, le_rfl⟩).congr Ψ hP
            (h₁.trans (hD ⟨1, zero_le_one, le_rfl⟩).symm))).symm

/-- **Values are constant along a moving diagram** through which one list stays regular. -/
theorem HasValue.eq_of_family_of_list {S D₀ D₁ : SurfaceDiagram U A B}
    {F : ℝ → M × ℝ → M × ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2))
    (hface : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, F t x = x)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) S.support ∧
      ∃ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (F t))
    (h₀ : D₀.figure = S.figure.mapSpace (F 0)) (h₁ : D₁.figure = S.figure.mapSpace (F 1))
    {l : List (Opens M × ℝ)}
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ D : SurfaceDiagram U A B,
      D.figure = S.figure.mapSpace (F t) → D.IsSlabList P D.IsRegularLevel 0 l 1)
    {v₀ v₁ : Ψ.base hP A ⟶ Ψ.base hP B}
    (hv₀ : Ψ.HasValue hP D₀ l v₀) (hv₁ : Ψ.HasValue hP D₁ l v₁) : v₀ = v₁ := by
  choose D hD using fun t : Icc (0 : ℝ) 1 => (hS t t.2).2
  choose f hf using fun t : Icc (0 : ℝ) 1 => Ψ.exists_hasValue hP (hl t t.2 (D t) (hD t))
  have hconst : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
    have h := HasValue.eventually_of_stages Ψ hP hF hface (hS a a.2).1 (hD a) (hf a)
    filter_upwards [(continuous_subtype_val.tendsto a).eventually h] with t ht
    exact (hf t).unique Ψ hP (ht _ (hD t))
  calc v₀ = f ⟨0, le_rfl, zero_le_one⟩ := hv₀.unique Ψ hP
        ((hf ⟨0, le_rfl, zero_le_one⟩).congr Ψ hP (h₀.trans (hD ⟨0, le_rfl, zero_le_one⟩).symm))
    _ = f ⟨1, zero_le_one, le_rfl⟩ := hconst.apply_eq_of_preconnectedSpace _ _
    _ = v₁ := (hv₁.unique Ψ hP ((hf ⟨1, zero_le_one, le_rfl⟩).congr Ψ hP
        (h₁.trans (hD ⟨1, zero_le_one, le_rfl⟩).symm))).symm

end SkeinSystem

end RibbonGraphB

end
