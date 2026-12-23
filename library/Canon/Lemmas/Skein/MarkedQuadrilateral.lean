import Canon.Lemmas.Skein.MarkedSquareArc
import Canon.Skein.HomotopicMulticurves

/-!
# The marked quadrilateral

The unit square with its four corners marked is a compact marked surface: a disc with four
marked points on its boundary. For a smooth function `g` on `[0, 1]` with values in `[0, 1]`
and with `g 0` and `g 1` in `{0, 1}`, the graph `t ↦ (t, g t)` is an arc of this surface, from
a corner on the left side to a corner on the right side. Two such arcs with the same end points
are homotopic, through the graphs of the convex combinations of the two functions. An arc
whose image lies in the boundary of the square does not join two opposite corners.
-/

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff
open Skein HomotopicMulticurves

namespace MarkedSquare

attribute [local instance] factZeroLtOne connectedSpaceIcc

section Curves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold J ∞ S] {M : Set S}

/-- The two ends of an arc are marked points. -/
theorem ends_mem_marked (c : MarkedCurve J S M) (h : c.loop = false) :
    c.toFun 0 ∈ M ∧ c.toFun 1 ∈ M :=
  c.2.2.2.2.2.1 h

/-- The inner points of an arc and all points of a loop are not marked. -/
theorem toFun_notMem_marked (c : MarkedCurve J S M) (t : ℝ)
    (h : c.loop = true ∨ t ∈ Ioo 0 1) : c.toFun t ∉ M :=
  c.2.2.2.2.2.2 t h

/-- The parametrisation of a curve is continuous on its set of parameters. -/
theorem continuousOn_toFun (c : MarkedCurve J S M) :
    ContinuousOn c.toFun (MarkedCurve.domain c.loop) :=
  ContMDiffOn.continuousOn c.2.2.2.1

/-- An arc takes outside `[0, 1]` the value at the nearest end. -/
theorem toFun_eq_projIcc (c : MarkedCurve J S M) (h : c.loop = false) (t : ℝ) :
    c.toFun t = c.toFun (projIcc 0 1 zero_le_one t) :=
  c.2.2.1 h t

/-- A curve is homotopic to itself, by the constant family. -/
theorem homotopic_refl (c : MarkedCurve J S M) : c.Homotopic c :=
  ⟨fun _ => c, ⟨fun _ => rfl, c.2.2.2.1.comp
    (contDiff_snd.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ)).contMDiffOn
    fun _ hp => hp.2, fun _ _ => ⟨rfl, rfl⟩⟩, rfl, Or.inl rfl⟩

end Curves

/-- The model vector space of the square is a plane. -/
theorem fact_finrank :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

attribute [local instance] fact_finrank

/-- The four corners of the square. -/
def corners : Set Square := {(⊥, ⊥), (⊤, ⊥), (⊤, ⊤), (⊥, ⊤)}

/-- A curve of the square with its four corners marked. -/
abbrev SquareCurve : Type := MarkedCurve ((𝓡∂ 1).prod (𝓡∂ 1)) Square corners

/-- A point of the unit interval is its least point exactly when its value is `0`. -/
theorem eq_bot_iff_val {a : Icc (0 : ℝ) 1} : a = ⊥ ↔ (a : ℝ) = 0 :=
  ⟨fun h => by rw [h, Set.Icc.coe_bot], fun h => Subtype.ext (by rw [h, Set.Icc.coe_bot])⟩

/-- A point of the unit interval is its greatest point exactly when its value is `1`. -/
theorem eq_top_iff_val {a : Icc (0 : ℝ) 1} : a = ⊤ ↔ (a : ℝ) = 1 :=
  ⟨fun h => by rw [h, Set.Icc.coe_top], fun h => Subtype.ext (by rw [h, Set.Icc.coe_top])⟩

/-- The marked points of the quadrilateral are the four corners of the square. -/
theorem mem_marked_quad {p : Square} :
    p ∈ corners ↔ ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) := by
  obtain ⟨a, b⟩ := p
  simp only [corners, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, eq_bot_iff_val,
    eq_top_iff_val]
  tauto

/-- The boundary of the square consists of its four sides. -/
theorem mem_boundary_square {p : Square} :
    p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary Square ↔
      (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 ∨ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  obtain ⟨a, b⟩ := p
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  change (a, b) ∈ (univ : Set (Icc (0 : ℝ) 1)) ×ˢ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ∪
    ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ×ˢ (univ : Set (Icc (0 : ℝ) 1)) ↔ _
  simp only [mem_union, mem_prod, mem_univ, true_and, and_true, mem_insert_iff,
    mem_singleton_iff, eq_bot_iff_val, eq_top_iff_val]
  tauto

/-- The marked points of the quadrilateral lie on the boundary of the square. -/
theorem marked_quad_subset_boundary {p : Square} (hp : p ∈ corners) :
    p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary Square := by
  rw [mem_marked_quad] at hp
  rw [mem_boundary_square]
  tauto

/-- The point of the square with coordinates `(x, y)`, each clamped to `[0, 1]`. -/
def pt (x y : ℝ) : Square := (projIcc 0 1 zero_le_one x, projIcc 0 1 zero_le_one y)

theorem pt_fst {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ((pt x y).1 : ℝ) = x :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hx)

theorem pt_snd {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : ((pt x y).2 : ℝ) = y :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hy)

/-- A map into the square whose two coordinates are smooth real functions, with values in
`[0, 1]` on a set, is smooth on this set. -/
theorem contMDiffOn_pt {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {f₁ f₂ : N → ℝ} {s : Set N} (h₁ : ContMDiffOn J 𝓘(ℝ) ∞ f₁ s)
    (h₂ : ContMDiffOn J 𝓘(ℝ) ∞ f₂ s) (m₁ : MapsTo f₁ s (Icc 0 1))
    (m₂ : MapsTo f₂ s (Icc 0 1)) :
    ContMDiffOn J ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (fun x => pt (f₁ x) (f₂ x)) s :=
  (contMDiffOn_projIcc.comp h₁ m₁).prodMk (contMDiffOn_projIcc.comp h₂ m₂)

/-- A curve in the square whose first coordinate is the parameter has nowhere vanishing
velocity. -/
theorem mfderivWithin_ne_zero_of_fst {f : ℝ → Square}
    (hf : ContMDiffOn 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ f (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ((f t).1 : ℝ) = t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) f (Icc 0 1) t ≠ 0 := by
  intro h0
  have hF : MDifferentiableWithinAt 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) f (Icc 0 1) t :=
    (hf t ht).mdifferentiableWithinAt (by simp)
  have hs := uniqueDiffOn_Icc zero_lt_one t ht
  have hg : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      ((fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ Prod.fst) :=
    contMDiff_subtypeVal_Icc.comp
      (contMDiff_fst (M := Icc (0 : ℝ) 1) (N := Icc (0 : ℝ) 1))
  have k : fderivWithin ℝ (((fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ Prod.fst) ∘ f)
      (Icc 0 1) t = 0 := by
    rw [← mfderivWithin_eq_fderivWithin, mfderiv_comp_mfderivWithin t
      ((hg _).mdifferentiableAt (by simp)) hF hs.uniqueMDiffWithinAt, h0]
    exact ContinuousLinearMap.comp_zero _
  have hcongr : ∀ u ∈ Icc (0 : ℝ) 1,
      (((fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ Prod.fst) ∘ f) u = id u := fun u hu => h u hu
  rw [fderivWithin_congr hcongr (hcongr t ht)] at k
  exact fderivWithin_ne_zero_of_hasDerivAt (hasDerivAt_id t) hs one_ne_zero (by simpa using k)

/-- The arc `t ↦ (t, g t)` of the marked quadrilateral, for a smooth function `g` with values
in `[0, 1]` on `[0, 1]` and with `g 0` and `g 1` in `{0, 1}`: the graph of `g`, from a corner on
the left side of the square to a corner on its right side. -/
def graphArc (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hI : MapsTo g (Icc 0 1) (Icc 0 1))
    (h0 : g 0 = 0 ∨ g 0 = 1) (h1 : g 1 = 0 ∨ g 1 = 1) : SquareCurve :=
  ⟨(false, fun t => pt t (g (projIcc 0 1 zero_le_one t))), by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro h
      exact absurd h (by decide)
    · intro _ t
      simp only [pt, projIcc_val]
    · rw [show MarkedCurve.domain false = Icc 0 1 from if_neg (by decide)]
      refine contMDiffOn_pt contMDiffOn_id
        (hg.contMDiff.contMDiffOn.congr fun t ht => ?_) (mapsTo_id _) fun t ht => ?_
      · rw [projIcc_of_mem _ ht]
      · rw [projIcc_of_mem _ ht]
        exact hI ht
    · intro t ht
      rw [show MarkedCurve.domain false = Icc 0 1 from if_neg (by decide)] at ht ⊢
      refine mfderivWithin_ne_zero_of_fst ?_ (fun u hu => pt_fst hu) ht
      refine contMDiffOn_pt contMDiffOn_id
        (hg.contMDiff.contMDiffOn.congr fun t ht => ?_) (mapsTo_id _) fun t ht => ?_
      · rw [projIcc_of_mem _ ht]
      · rw [projIcc_of_mem _ ht]
        exact hI ht
    · intro _
      have e0 : ((projIcc (0 : ℝ) 1 zero_le_one 0 : Icc (0 : ℝ) 1) : ℝ) = 0 := by simp
      have e1 : ((projIcc (0 : ℝ) 1 zero_le_one 1 : Icc (0 : ℝ) 1) : ℝ) = 1 := by simp
      constructor
      · rw [mem_marked_quad, pt_fst (left_mem_Icc.2 zero_le_one), e0]
        refine ⟨Or.inl rfl, ?_⟩
        rcases h0 with h | h <;> rw [h] <;> simp [pt]
      · rw [mem_marked_quad, pt_fst (right_mem_Icc.2 zero_le_one), e1]
        refine ⟨Or.inr rfl, ?_⟩
        rcases h1 with h | h <;> rw [h] <;> simp [pt]
    · intro t ht
      rcases ht with h | ht
      · exact absurd h (by decide)
      rw [mem_marked_quad, pt_fst (Ioo_subset_Icc_self ht)]
      rintro ⟨h | h, -⟩
      · exact ht.1.ne' h
      · exact ht.2.ne h⟩

section GraphArc

variable {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hI : MapsTo g (Icc 0 1) (Icc 0 1))
  (h0 : g 0 = 0 ∨ g 0 = 1) (h1 : g 1 = 0 ∨ g 1 = 1)

/-- The graph of `g` is an arc. -/
theorem graphArc_isArc : (graphArc g hg hI h0 h1).loop = false := rfl

/-- The point of the graph of `g` at a parameter `t` of `[0, 1]` is `(t, g t)`. -/
theorem graphArc_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (graphArc g hg hI h0 h1).toFun t = pt t (g t) := by
  simp only [MarkedCurve.toFun, graphArc, projIcc_of_mem _ ht]

/-- The first coordinate of the point of the graph of `g` at a parameter `t` of `[0, 1]`. -/
theorem graphArc_fst {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (((graphArc g hg hI h0 h1).toFun t).1 : ℝ) = t :=
  pt_fst ht

/-- The second coordinate of the point of the graph of `g` at a parameter `t` of `[0, 1]`. -/
theorem graphArc_snd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (((graphArc g hg hI h0 h1).toFun t).2 : ℝ) = g t := by
  rw [graphArc_apply hg hI h0 h1 ht]
  exact pt_snd (hI ht)

/-- The graph of `g` has no double point. -/
theorem graphArc_injOn : InjOn (graphArc g hg hI h0 h1).toFun (Icc 0 1) := fun s hs t ht h => by
  rw [← graphArc_fst hg hI h0 h1 hs, ← graphArc_fst hg hI h0 h1 ht, h]

/-- The graph of `g` lies in the boundary of the square as soon as `g` is constant on `[0, 1]`:
it is then the bottom side or the top side. -/
theorem range_graphArc_subset_boundary (hz : ∀ t ∈ Icc (0 : ℝ) 1, g t = g 0) :
    range (graphArc g hg hI h0 h1).toFun ⊆ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary Square := by
  rintro _ ⟨t, rfl⟩
  rw [toFun_eq_projIcc (graphArc g hg hI h0 h1) rfl t, mem_boundary_square,
    graphArc_snd hg hI h0 h1 (projIcc 0 1 zero_le_one t).2, hz _ (projIcc 0 1 zero_le_one t).2]
  exact Or.inr (Or.inr h0)

end GraphArc

/-- Two graphs over the bottom side with the same end points are homotopic, through the graphs
of the convex combinations `(1 - s) g₀ + s g₁`. -/
theorem graphArc_homotopic {g₀ g₁ : ℝ → ℝ} (hg₀ : ContDiff ℝ ∞ g₀) (hg₁ : ContDiff ℝ ∞ g₁)
    (hI₀ : MapsTo g₀ (Icc 0 1) (Icc 0 1)) (hI₁ : MapsTo g₁ (Icc 0 1) (Icc 0 1))
    (h₀0 : g₀ 0 = 0 ∨ g₀ 0 = 1) (h₀1 : g₀ 1 = 0 ∨ g₀ 1 = 1)
    (h₁0 : g₁ 0 = 0 ∨ g₁ 0 = 1) (h₁1 : g₁ 1 = 0 ∨ g₁ 1 = 1)
    (e0 : g₀ 0 = g₁ 0) (e1 : g₀ 1 = g₁ 1) :
    (graphArc g₀ hg₀ hI₀ h₀0 h₀1).Homotopic (graphArc g₁ hg₁ hI₁ h₁0 h₁1) := by
  have hIs : ∀ s : I, MapsTo (fun t => (1 - (s : ℝ)) * g₀ t + s * g₁ t) (Icc 0 1) (Icc 0 1) := by
    intro s t ht
    have a := hI₀ ht
    have b := hI₁ ht
    have hs := s.2
    constructor
    · have := mul_nonneg (sub_nonneg.2 hs.2) a.1
      have := mul_nonneg hs.1 b.1
      linarith
    · have := mul_le_mul_of_nonneg_left a.2 (sub_nonneg.2 hs.2)
      have := mul_le_mul_of_nonneg_left b.2 hs.1
      linarith
  let Hf : I → SquareCurve := fun s =>
    graphArc (fun t => (1 - (s : ℝ)) * g₀ t + s * g₁ t)
      ((contDiff_const.mul hg₀).add (contDiff_const.mul hg₁)) (hIs s)
      (by rw [← e0]; rcases h₀0 with h | h <;> [left; right] <;> rw [h] <;> ring)
      (by rw [← e1]; rcases h₀1 with h | h <;> [left; right] <;> rw [h] <;> ring)
  refine ⟨Hf, ⟨fun _ => rfl, ?_, fun _ s => ?_⟩, ?_, Or.inl ?_⟩
  · rw [show MarkedCurve.domain (Hf 0).loop = Icc 0 1 from if_neg Bool.false_ne_true]
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (fun p : ℝ × ℝ => (1 - p.1) * g₀ p.2 + p.1 * g₁ p.2) := by
      exact (((contDiff_const.sub contDiff_fst).mul (hg₀.comp contDiff_snd)).add
        (contDiff_fst.mul (hg₁.comp contDiff_snd))).contMDiff
    refine (contMDiffOn_pt (f₁ := fun p : ℝ × ℝ => p.2) contDiff_snd.contMDiff.contMDiffOn
      hsm.contMDiffOn (fun p hp => hp.2) fun p hp => ?_).congr fun p hp => ?_
    · exact hIs ⟨p.1, hp.1⟩ hp.2
    · simp only [Hf, MarkedCurve.toFun, graphArc, projIcc_of_mem _ hp.1, projIcc_of_mem _ hp.2]
  · constructor <;> simp [Hf, MarkedCurve.toFun, graphArc, e0, e1, ← add_mul]
  · simp only [Hf, graphArc, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]; rfl
  · simp only [Hf, MarkedCurve.toFun, graphArc, Set.Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]

/-- An arc of the marked quadrilateral whose image lies in the boundary of the square does not
join two opposite corners: on the way it would pass through one of the other two corners, which
are marked. -/
theorem not_range_subset_boundary_of_opposite {d : SquareCurve} (hd : d.loop = false)
    (hx : ((d.toFun 0).1 : ℝ) + (d.toFun 1).1 = 1) (hy : ((d.toFun 0).2 : ℝ) + (d.toFun 1).2 = 1) :
    ¬range d.toFun ⊆ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary Square := by
  intro hb
  have hdom : MarkedCurve.domain d.loop = Icc 0 1 := by
    rw [show d.loop = false from hd]
    exact if_neg (by decide)
  have hc : ContinuousOn d.toFun (Icc 0 1) := by
    have := continuousOn_toFun d
    rwa [hdom] at this
  obtain ⟨ha, hb'⟩ := mem_marked_quad.1 (ends_mem_marked d hd).1
  set a : ℝ := ((d.toFun 0).1 : ℝ) with ha'
  set b : ℝ := ((d.toFun 0).2 : ℝ) with hb''
  let f : ℝ → ℝ := fun t => |((d.toFun t).1 : ℝ) - a| + |((d.toFun t).2 : ℝ) - b|
  have hf : ContinuousOn f (Icc 0 1) :=
    ((continuous_subtype_val.comp_continuousOn (continuous_fst.comp_continuousOn hc)).sub
      continuousOn_const).abs.add
    ((continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn hc)).sub
      continuousOn_const).abs
  have hf0 : f 0 = 0 := by simp only [f, ← ha', ← hb'', sub_self, abs_zero, add_zero]
  have hf1 : f 1 = 2 := by
    have e1 : ((d.toFun 1).1 : ℝ) - a = 1 - 2 * a := by linarith
    have e2 : ((d.toFun 1).2 : ℝ) - b = 1 - 2 * b := by linarith
    simp only [f, e1, e2]
    rcases ha with h | h <;> rcases hb' with h' | h' <;> rw [h, h'] <;> norm_num
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf
    (show (1 : ℝ) ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; norm_num)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [hf0] at hft
    norm_num at hft
  have ht1 : t ≠ 1 := by
    rintro rfl
    rw [hf1] at hft
    norm_num at hft
  refine toFun_notMem_marked d t (Or.inr ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩) ?_
  have hbt := hb (mem_range_self t)
  rw [mem_boundary_square] at hbt
  rw [mem_marked_quad]
  have hft' : |((d.toFun t).1 : ℝ) - a| + |((d.toFun t).2 : ℝ) - b| = 1 := hft
  have hx01 := (d.toFun t).1.2
  have hy01 := (d.toFun t).2.2
  have key : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → (v = 0 ∨ v = 1) → (|u - v| = 0 ∨ |u - v| = 1) →
      u = 0 ∨ u = 1 := by
    intro u v hu hv h
    rcases hv with rfl | rfl
    · rw [sub_zero, abs_of_nonneg hu.1] at h
      exact h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.2)] at h
      rcases h with h | h
      · right
        linarith
      · left
        linarith
  have key' : ∀ u v : ℝ, (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) → |u - v| = 0 ∨ |u - v| = 1 := by
    rintro u v (rfl | rfl) (rfl | rfl) <;> norm_num
  have hxy : (((d.toFun t).1 : ℝ) = 0 ∨ ((d.toFun t).1 : ℝ) = 1) ∨
      (((d.toFun t).2 : ℝ) = 0 ∨ ((d.toFun t).2 : ℝ) = 1) := by tauto
  rcases hxy with e | e
  · refine ⟨e, key _ b hy01 hb' ?_⟩
    rcases key' _ a e ha with h | h
    · right
      linarith
    · left
      linarith
  · refine ⟨key _ a hx01 ha ?_, e⟩
    rcases key' _ b e hb' with h | h
    · right
      linarith
    · left
      linarith

/-- The zero function has its values in `[0, 1]`. -/
theorem mapsTo_zero : MapsTo (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) (Icc 0 1) :=
  fun _ _ => ⟨le_rfl, zero_le_one⟩

/-- The function `t ↦ t (1 - t)` has its values in `[0, 1]` on `[0, 1]`. -/
theorem mapsTo_mul_one_sub : MapsTo (fun t : ℝ => t * (1 - t)) (Icc 0 1) (Icc 0 1) :=
  fun t ht => ⟨mul_nonneg ht.1 (sub_nonneg.2 ht.2), by nlinarith [ht.1, ht.2]⟩

/-- The bottom side of the square, from the corner `(0, 0)` to the corner `(1, 0)`. -/
def bottomSide : SquareCurve :=
  graphArc (fun _ => 0) contDiff_const mapsTo_zero (Or.inl rfl) (Or.inl rfl)

/-- The diagonal of the square, from the corner `(0, 0)` to the corner `(1, 1)`. -/
def diagonal : SquareCurve := graphArc id contDiff_id (mapsTo_id _) (Or.inl rfl) (Or.inr rfl)

/-- The parabola `t ↦ (t, t (1 - t))`, from the corner `(0, 0)` to the corner `(1, 0)` through
the interior of the square. -/
def parabola : SquareCurve :=
  graphArc (fun t => t * (1 - t)) (contDiff_id.mul (contDiff_const.sub contDiff_id))
    mapsTo_mul_one_sub (Or.inl (by ring)) (Or.inl (by ring))

/-- The bottom side lies in the boundary of the square. -/
theorem range_bottomSide_subset_boundary :
    range bottomSide.toFun ⊆ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary Square :=
  range_graphArc_subset_boundary _ _ _ _ fun _ _ => rfl

/-- The bottom side starts at the corner `(0, 0)`. -/
theorem bottomSide_zero : bottomSide.toFun 0 = (⊥, ⊥) :=
  Prod.ext (eq_bot_iff_val.2 (graphArc_fst _ _ _ _ (left_mem_Icc.2 zero_le_one)))
    (eq_bot_iff_val.2 (graphArc_snd _ _ _ _ (left_mem_Icc.2 zero_le_one)))

/-- The bottom side ends at the corner `(1, 0)`. -/
theorem bottomSide_one : bottomSide.toFun 1 = (⊤, ⊥) :=
  Prod.ext (eq_top_iff_val.2 (graphArc_fst _ _ _ _ (right_mem_Icc.2 zero_le_one)))
    (eq_bot_iff_val.2 (graphArc_snd _ _ _ _ (right_mem_Icc.2 zero_le_one)))

/-- The parabola is homotopic to the bottom side. -/
theorem parabola_homotopic_bottomSide : parabola.Homotopic bottomSide :=
  graphArc_homotopic _ _ _ _ _ _ _ _ (by ring) (by ring)

/-- The parabola passes through the point `(1/2, 1/4)`, which is not on the boundary of the
square. -/
theorem parabola_half_notMem_boundary :
    parabola.toFun (1 / 2) ∉ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary Square := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [mem_boundary_square, parabola, graphArc_fst _ _ _ _ hm, graphArc_snd _ _ _ _ hm]
  norm_num

/-- The diagonal joins two opposite corners of the square. -/
theorem diagonal_ends : ((diagonal.toFun 0).1 : ℝ) + (diagonal.toFun 1).1 = 1 ∧
    ((diagonal.toFun 0).2 : ℝ) + (diagonal.toFun 1).2 = 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [diagonal, graphArc_fst _ _ _ _ h0, graphArc_fst _ _ _ _ h1, graphArc_snd _ _ _ _ h0,
    graphArc_snd _ _ _ _ h1]
  norm_num

end MarkedSquare

end
