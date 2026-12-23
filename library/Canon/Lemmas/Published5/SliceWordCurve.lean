/-
The slices of figures that are made of ribbons along curves.
-/
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Published5.SliceWord

/-!
# Strands along curves

A ribbon along a curve that meets every level at most once, with its framing towards the viewer, is
a strand of a slice (`Published5.LevelStrand`).  The figures in the slices of a ribbon graph are
unions of such ribbons.

## Main results

* `Published5.IsDrawnBy.sup`: the strands and coupons of the union of two figures.
* `Published5.exists_isDrawnBy_curveFigureOn`: a ribbon along a curve that meets every level at most
  once is drawn by one strand.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The union of two figures is drawn by the strands of both and has the coupons of both. -/
theorem IsDrawnBy.sup {F G : Figure C} {s t : ℝ} {N M : List (LevelStrand C)}
    {K J : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} (hF : IsDrawnBy F s t N K)
    (hG : IsDrawnBy G s t M J) : IsDrawnBy (F ⊔ G) s t (N ++ M) (K ∪ J) := by
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · refine ⟨(hF.1 a ha).1, fun h hh => ?_⟩
      obtain ⟨z, hz, hza⟩ := (hF.1 a ha).2 h hh
      exact ⟨z, Or.inl hz, hza⟩
    · refine ⟨(hG.1 a ha).1, fun h hh => ?_⟩
      obtain ⟨z, hz, hza⟩ := (hG.1 a ha).2 h hh
      exact ⟨z, Or.inr hz, hza⟩
  · rintro z (hz | hz) hzh
    · obtain ⟨a, ha, hza⟩ := hF.2.1 z hz hzh
      exact ⟨a, List.mem_append_left _ ha, hza⟩
    · obtain ⟨a, ha, hza⟩ := hG.2.1 z hz hzh
      exact ⟨a, List.mem_append_right _ ha, hza⟩
  · rw [← hF.2.2, ← hG.2.2]
    ext w
    constructor
    · rintro ⟨hw | hw, hq⟩
      · exact Or.inl ⟨hw, hq⟩
      · exact Or.inr ⟨hw, hq⟩
    · rintro (⟨hw, hq⟩ | ⟨hw, hq⟩)
      · exact ⟨Or.inl hw, hq⟩
      · exact ⟨Or.inr hw, hq⟩

/-- A curve that meets every level at most once is given by a continuous function of the height. -/
theorem exists_place {γ : ℝ → ℝ × ℝ × ℝ} {α β : ℝ} (hγ : ContinuousOn γ (Icc α β))
    (hinj : InjOn (fun s => (γ s).2.2) (Icc α β)) :
    ∃ P : ℝ → ℝ × ℝ, ContinuousOn P ((fun s => (γ s).2.2) '' Icc α β) ∧
      ∀ s ∈ Icc α β, P (γ s).2.2 = ((γ s).1, (γ s).2.1) := by
  classical
  let f : Icc α β → ℝ := fun s => (γ s).2.2
  have hf : Continuous f :=
    (continuous_snd.comp continuous_snd).comp (continuousOn_iff_continuous_domRestrict.1 hγ)
  have he : Topology.IsClosedEmbedding f := hf.isClosedEmbedding fun s s' h =>
    Subtype.ext (hinj s.2 s'.2 h)
  let e : Icc α β ≃ₜ range f := he.isEmbedding.toHomeomorph
  let q : range f → ℝ × ℝ := fun h => ((γ (e.symm h)).1, (γ (e.symm h)).2.1)
  have hγ' : Continuous fun s : Icc α β => γ s := continuousOn_iff_continuous_domRestrict.1 hγ
  have hq : Continuous q :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp hγ').comp e.symm.continuous
  let P : ℝ → ℝ × ℝ := fun h => if hh : h ∈ range f then q ⟨h, hh⟩ else 0
  have hP : ∀ h : range f, P h = q h := fun h => dif_pos h.2
  refine ⟨P, ?_, fun s hs => ?_⟩
  · rw [image_eq_range, continuousOn_iff_continuous_domRestrict]
    exact hq.congr fun h => (hP h).symm
  · refine (hP (e ⟨s, hs⟩)).trans ?_
    simp only [q, e.symm_apply_apply]

/-- A ribbon along a curve that meets every level at most once, with its framing towards the viewer,
is drawn by one strand. -/
theorem exists_isDrawnBy_curveFigureOn {γ ν : ℝ → ℝ × ℝ × ℝ} {α β lo hi σ : ℝ}
    (hγ : ContinuousOn γ (Icc α β)) (hinj : InjOn (fun s => (γ s).2.2) (Icc α β))
    (himg : (fun s => (γ s).2.2) '' Icc α β = Icc lo hi) (hν : ∀ s, ∃ b > (0 : ℝ), ν s = (b, 0, 0))
    (hσ0 : σ ≠ 0) (a : (ribbonSig C).Label) (hσ : ∀ s ∈ Icc α β, (γ s).2.2 ∈ Ioo lo hi →
      0 < outward a.down.2 * (σ * (deriv γ s).2.2)) :
    ∃ P : ℝ → ℝ × ℝ, (∀ s ∈ Icc α β, P (γ s).2.2 = ((γ s).1, (γ s).2.1)) ∧
      ∀ s t : ℝ, IsDrawnBy (curveFigureOn (Icc α β) γ ν σ a.down.1) s t [⟨lo, hi, P, a⟩] ∅ := by
  obtain ⟨P, hP, hPγ⟩ := exists_place hγ hinj
  have key : ∀ s ∈ Icc α β, ∀ x > (0 : ℝ), ∀ b > (0 : ℝ), ∀ e : ℝ,
      LevelStrand.Carries ⟨lo, hi, P, a⟩
        (γ s, (x * σ) • deriv γ s, b • ν s + e • deriv γ s, a.down.1) := by
    intro s hs x hx b hb e
    obtain ⟨b', hb', hν'⟩ := hν s
    refine ⟨himg ▸ mem_image_of_mem _ hs, ?_, rfl, ⟨b * b', mul_pos hb hb', e / (x * σ), ?_⟩,
      fun h => ?_⟩
    · simp only [LevelStrand.point, LevelStrand.place, hPγ s hs]
    · rw [hν', smul_smul, div_mul_cancel₀ _ (mul_ne_zero hx.ne' hσ0)]
      simp
    · have := mul_pos hx (hσ s hs h)
      simp only [Prod.smul_snd, smul_eq_mul]
      linarith
  refine ⟨P, hPγ, fun s t => ⟨?_, ?_, ?_⟩⟩
  · intro a' ha'
    obtain rfl := List.mem_singleton.1 ha'
    refine ⟨himg ▸ hP, fun h hh => ?_⟩
    obtain ⟨s, hs, rfl⟩ := himg.symm ▸ hh
    exact ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl, key s hs 1 one_pos 1 one_pos 0⟩
  · rintro _ ⟨s, hs, x, hx, b, hb, e, rfl⟩ -
    exact ⟨_, List.mem_singleton_self _, key s hs x hx b hb e⟩
  · simp

end Published5
