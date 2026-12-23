/-
A diagram is isomorphic to its stacks with vertical ribbons.
-/
import Canon.Lemmas.RibbonGraph.HeightProfiles
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.Surface.Motion
import Canon.Lemmas.RibbonGraph.Surface.Verticals

/-!
# Vertical ribbons are units for stacking, up to isotopy

Near its bottom and its top a diagram consists of vertical ribbons. A change of heights which is
the identity near these faces and is `h ↦ h / 2`, or `h ↦ (h + 1) / 2`, between the two collars
carries the diagram onto a stack with vertical ribbons, and the linear interpolation to the
identity is a motion of the diagram.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_height`: changes of heights are isotopic to the
  identity.
* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_isStack_top`,
  `RibbonGraphB.SurfaceDiagram.exists_isomorphic_isStack_bottom`: the units.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

variable (S : SurfaceDiagram U A B)

/-- Between the collars lies the rest of a diagram; the collars are segments. -/
theorem figure_eq_sup_segments_both {δ : ℝ} (hδ : δ < 1 / 2)
    (hend : ∀ top z, |z.1.2 - level top| ≤ δ →
      (z ∈ S.figure.1 ↔ z ∈ (if top then B else A).cylinder.1)) :
    S.figure = ({z | z ∈ S.figure.1 ∧ z.1.2 ∈ Ioo δ (1 - δ)}, S.figure.2) ⊔ A.segments (Icc 0 δ) ⊔
      B.segments (Icc (1 - δ) 1) := by
  have hb := congrArg Prod.fst
    (S.figure_eq_sup_segments_bottom (by linarith) fun z hz => hend false z hz)
  have ht := congrArg Prod.fst
    (S.figure_eq_sup_segments_top (by linarith) fun z hz => hend true z hz)
  simp only [Prod.fst_sup, sup_eq_union] at hb ht
  refine Prod.ext ?_ ((union_empty _).symm.trans (union_empty _).symm)
  ext z
  simp only [Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
  constructor
  · intro hz
    rcases hb.subset hz with ⟨-, h⟩ | h
    · rcases ht.subset hz with ⟨-, h'⟩ | h'
      · exact Or.inl (Or.inl ⟨hz, h, h'⟩)
      · exact Or.inr h'
    · exact Or.inl (Or.inr h)
  · rintro ((⟨hz, -⟩ | h) | h)
    · exact hz
    · exact hb.symm.subset (Or.inr h)
    · exact ht.symm.subset (Or.inr h)

variable [T2Space M]

/-- A change of heights with positive derivative that is the identity near `0` and near `1`
carries a diagram onto an isomorphic one. -/
theorem exists_isomorphic_height {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ h, 0 < deriv φ h)
    (h0 : ∀ᶠ h in 𝓝 0, φ h = h) (h1 : ∀ᶠ h in 𝓝 1, φ h = h) :
    ∃ E : SurfaceDiagram U A B,
      S.Isomorphic E ∧ E.figure = S.figure.mapSpace fun y : M × ℝ => (y.1, φ y.2) := by
  set g : ℝ → ℝ → ℝ := fun t h => (1 - t) * h + t * φ h
  have hgd : ∀ t h, HasDerivAt (g t) ((1 - t) + t * deriv φ h) h := fun t h => by
    have := ((hasDerivAt_id h).const_mul (1 - t)).add
      ((hφ.differentiable (by simp) h).hasDerivAt.const_mul t)
    rwa [mul_one] at this
  have hgpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ h, 0 < deriv (g t) h := by
    intro t ht h
    rw [(hgd t h).deriv]
    rcases ht.1.eq_or_lt with rfl | h'
    · norm_num
    · exact add_pos_of_nonneg_of_pos (by linarith [ht.2]) (mul_pos h' (hd h))
  have hg01 : ∀ t, g t 0 = 0 ∧ g t 1 = 1 := fun t => by
    constructor
    · simp [g, h0.self_of_nhds]
    · simp [g, h1.self_of_nhds]
  have hD : ∀ t, ∀ (x : M × ℝ) v, spaceMapDeriv (fun y : M × ℝ => (y.1, g t y.2)) x v =
      (v.1, v.2.1, deriv (g t) x.2 * v.2.2) := fun t x v => by
    rw [← spaceMapCLM_apply]
    exact spaceMapCLM_height (hgd t x.2).differentiableAt v
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => ((z.2.1, g z.1 z.2.2) : M × ℝ)) := by
    refine (contMDiff_fst.comp contMDiff_snd).prodMk ?_
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2 :=
      ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
        (contDiff_fst.mul (hφ.comp contDiff_snd))
    exact hc.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))
  obtain ⟨E, hE, hfig⟩ := S.exists_isomorphic_of_motion
    (F := fun t y => (y.1, g t y.2)) isOpen_univ (subset_univ _) hsmooth.contMDiffOn
    (fun x _ => by simp [g])
    (fun t ht => fun x _ y _ hxy => Prod.ext (congrArg (fun z : M × ℝ => z.1) hxy :)
      ((strictMono_of_deriv_pos (hgpos t ht)).injective (congrArg (fun z : M × ℝ => z.2) hxy :)))
    (fun t ht x _ => by simp only [hD, det3]; linarith [hgpos t ht x.2])
    (fun t ht c q hq => by
      rw [hD]
      exact mul_pos (hgpos t ht _) (S.plaque_upward c q hq))
    (fun t ht x _ hx1 hx2 => ⟨hx1, by
      have hm := strictMono_of_deriv_pos (hgpos t ht)
      exact ⟨(hg01 t).1 ▸ hm hx2.1, (hg01 t).2 ▸ hm hx2.2⟩⟩)
    (fun top a _ => by
      have hev : ∀ᶠ h in 𝓝 (level top), φ h = h := by cases top <;> simpa [level]
      filter_upwards [(continuousAt_snd.tendsto
        (x := ((a.1.proj, level top) : M × ℝ))).eventually hev] with x hx t
      exact Prod.ext rfl (by simp [g, hx]; ring))
  refine ⟨E, hE.isomorphic,
    hfig.trans (congrArg (fun Θ => S.figure.mapSpace Θ) (funext fun y => ?_))⟩
  simp [g]

/-- The image of a diagram under the profile that squeezes it between its collars. -/
theorem exists_isomorphic_squeeze (side : Bool) :
    ∃ (E : SurfaceDiagram U A B) (φ : ℝ → ℝ) (δ : ℝ), S.Isomorphic E ∧ 0 < δ ∧ δ < 1 / 2 ∧
      StrictMono φ ∧ ContDiff ℝ ∞ φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      φ δ = (level side + δ) / 2 ∧ φ (1 - δ) = (level side + (1 - δ)) / 2 ∧
      E.figure = SurfaceFigure.mapSpace (surfaceSqueeze side)
          ({z | z ∈ S.figure.1 ∧ z.1.2 ∈ Ioo δ (1 - δ)}, S.figure.2) ⊔ A.segments (φ '' Icc 0 δ) ⊔
            B.segments (φ '' Icc (1 - δ) 1) ∧
      S.figure.mapSpace (surfaceSqueeze side) =
        SurfaceFigure.mapSpace (surfaceSqueeze side)
          ({z | z ∈ S.figure.1 ∧ z.1.2 ∈ Ioo δ (1 - δ)}, S.figure.2) ⊔
            A.segments ((fun h => (level side + h) / 2) '' Icc 0 δ) ⊔
          B.segments ((fun h => (level side + h) / 2) '' Icc (1 - δ) 1) := by
  obtain ⟨δ, hδ, hδ2, hend, hpl⟩ := S.exists_end_collar
  have hs := level_mem_Icc side
  obtain ⟨φ, hφ, hd, h0, h1, hmid, hmono, -, e0, e1⟩ :=
    exists_height_profile (a := 1 / 2) (b := level side / 2) (p := δ) (q := 1 - δ) (by norm_num)
      hδ (by linarith) (by linarith) (by linarith [hs.1]) (by linarith [hs.2])
  have hval : ∀ h ∈ Icc δ (1 - δ), φ h = (level side + h) / 2 := fun h hh => by
    rw [(hmid h hh).1]
    ring
  obtain ⟨E, hE, hfig⟩ := S.exists_isomorphic_height hφ hd h0 h1
  have hsplit := S.figure_eq_sup_segments_both hδ2 hend
  set body : SurfaceFigure M C := ({z | z ∈ S.figure.1 ∧ z.1.2 ∈ Ioo δ (1 - δ)}, S.figure.2)
  have hbody : body.across (fun y : M × ℝ => (y.1, φ y.2)) =
      body.across (surfaceSqueeze side) := by
    refine SurfaceFigure.across_congr _ (fun z hz => ?_) fun w hw q =>
      Prod.ext rfl (hval _ (Ioo_subset_Icc_self (hpl w hw q)))
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz.2] with y hy
    exact Prod.ext rfl (hval _ (Ioo_subset_Icc_self hy))
  have hsq : ∀ h : ℝ, deriv (fun h : ℝ => (level side + h) / 2) h = 1 / 2 := fun h => by simp
  refine ⟨E, φ, δ, hE, hδ, hδ2, hmono, hφ, e0, e1, hval δ ⟨le_rfl, by linarith⟩,
    hval _ ⟨by linarith, le_rfl⟩, ?_, ?_⟩
  · rw [hfig, ← SurfaceFigure.across_eq_mapSpace]
    conv_lhs => rw [hsplit]
    rw [SurfaceFigure.across_sup, SurfaceFigure.across_sup, hbody,
      A.segments_across_height (hφ.differentiable (by simp)) fun t _ => hd t,
      B.segments_across_height (hφ.differentiable (by simp)) fun t _ => hd t,
      SurfaceFigure.across_eq_mapSpace]
  · rw [← SurfaceFigure.across_eq_mapSpace]
    conv_lhs => rw [hsplit]
    rw [SurfaceFigure.across_sup, SurfaceFigure.across_sup]
    have hh : (surfaceSqueeze side : M × ℝ → M × ℝ) =
        fun y : M × ℝ => (y.1, (fun h => (level side + h) / 2) y.2) := rfl
    rw [hh, A.segments_across_height (φ := fun h : ℝ => (level side + h) / 2) (by fun_prop)
      (fun t _ => by rw [hsq]; norm_num),
      B.segments_across_height (φ := fun h : ℝ => (level side + h) / 2) (by fun_prop)
      (fun t _ => by rw [hsq]; norm_num), ← hh,
      SurfaceFigure.across_eq_mapSpace]

/-- **Vertical ribbons above a diagram.** A diagram is isomorphic to a stack of itself below
vertical ribbons. -/
theorem exists_isomorphic_isStack_top :
    ∃ E : SurfaceDiagram U A B, S.Isomorphic E ∧ S.IsStack (verticals B) E := by
  obtain ⟨E, φ, δ, hE, hδ, hδ2, hmono, hφ, e0, e1, eδ, eδ', hfig, hsq⟩ :=
    S.exists_isomorphic_squeeze false
  have key : E.figure = S.figure.mapSpace (surfaceSqueeze false) ⊔
      (verticals B).figure.mapSpace (surfaceSqueeze true) := by
    have hh : (surfaceSqueeze true : M × ℝ → M × ℝ) =
        fun y : M × ℝ => (y.1, (fun h : ℝ => (level true + h) / 2) y.2) := rfl
    rw [hfig, hsq, isVertical_verticals B, B.cylinder_eq_segments,
      ← SurfaceFigure.across_eq_mapSpace (surfaceSqueeze true), hh,
      B.segments_across_height (φ := fun h : ℝ => (level true + h) / 2) (by fun_prop)
        (fun t _ => by simp),
      sup_assoc, sup_assoc,
      sup_assoc, ← B.segments_union]
    rw [ContinuousOn.image_Icc_of_monotoneOn hδ.le hφ.continuous.continuousOn
        (hmono.monotone.monotoneOn _),
      ContinuousOn.image_Icc_of_monotoneOn (by linarith : 1 - δ ≤ 1) hφ.continuous.continuousOn
        (hmono.monotone.monotoneOn _),
      ContinuousOn.image_Icc_of_monotoneOn hδ.le (by fun_prop)
        (Monotone.monotoneOn (fun u v huv => by linarith) _),
      ContinuousOn.image_Icc_of_monotoneOn (by linarith : 1 - δ ≤ 1) (by fun_prop)
        (Monotone.monotoneOn (fun u v huv => by linarith) _),
      ContinuousOn.image_Icc_of_monotoneOn zero_le_one (by fun_prop)
        (Monotone.monotoneOn (fun u v huv => by linarith) _), e0, e1, eδ, eδ']
    simp only [level, Bool.false_eq_true, if_false, if_true, zero_add, zero_div]
    rw [show ((1 : ℝ) + 0) / 2 = 1 / 2 by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
      Icc_union_Icc_eq_Icc (by linarith) (by norm_num)]
  exact ⟨E, hE, congrArg Prod.fst key, congrArg Prod.snd key⟩

/-- **Vertical ribbons below a diagram.** A diagram is isomorphic to a stack of vertical ribbons
below itself. -/
theorem exists_isomorphic_isStack_bottom :
    ∃ E : SurfaceDiagram U A B, S.Isomorphic E ∧ (verticals A).IsStack S E := by
  obtain ⟨E, φ, δ, hE, hδ, hδ2, hmono, hφ, e0, e1, eδ, eδ', hfig, hsq⟩ :=
    S.exists_isomorphic_squeeze true
  have key : E.figure = (verticals A).figure.mapSpace (surfaceSqueeze false) ⊔
      S.figure.mapSpace (surfaceSqueeze true) := by
    have hh : (surfaceSqueeze false : M × ℝ → M × ℝ) =
        fun y : M × ℝ => (y.1, (fun h : ℝ => (level false + h) / 2) y.2) := rfl
    rw [hfig, hsq, isVertical_verticals A, A.cylinder_eq_segments,
      ← SurfaceFigure.across_eq_mapSpace (surfaceSqueeze false), hh,
      A.segments_across_height (φ := fun h : ℝ => (level false + h) / 2) (by fun_prop)
        (fun t _ => by simp),
      sup_comm (A.segments _) (_ ⊔ _), sup_right_comm _ (B.segments _),
      sup_assoc _ (A.segments _) (A.segments _), ← A.segments_union]
    rw [ContinuousOn.image_Icc_of_monotoneOn hδ.le hφ.continuous.continuousOn
        (hmono.monotone.monotoneOn _),
      ContinuousOn.image_Icc_of_monotoneOn (by linarith : 1 - δ ≤ 1) hφ.continuous.continuousOn
        (hmono.monotone.monotoneOn _),
      ContinuousOn.image_Icc_of_monotoneOn hδ.le (by fun_prop)
        (Monotone.monotoneOn (fun u v huv => by linarith) _),
      ContinuousOn.image_Icc_of_monotoneOn (by linarith : 1 - δ ≤ 1) (by fun_prop)
        (Monotone.monotoneOn (fun u v huv => by linarith) _),
      ContinuousOn.image_Icc_of_monotoneOn zero_le_one (by fun_prop)
        (Monotone.monotoneOn (fun u v huv => by linarith) _), e0, e1, eδ, eδ']
    simp only [level, Bool.false_eq_true, if_false, if_true, zero_add, zero_div]
    rw [show ((1 : ℝ) + 0) / 2 = 1 / 2 by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
      union_comm (Icc (1 / 2) ((1 + δ) / 2)), Icc_union_Icc_eq_Icc (by norm_num) (by linarith)]
  exact ⟨E, hE, congrArg Prod.fst key, congrArg Prod.snd key⟩

end SurfaceDiagram

end RibbonGraphB

end
