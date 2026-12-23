/-
Padding a diagram over a surface with vertical segments below and above.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.Surface.LevelMap

/-!
# Padding a diagram with vertical segments

The diagram `S` squeezed into the heights `[1 / 3, 2 / 3]`, with vertical segments over its bottom
below and over its top above, is the figure of a diagram isomorphic to `S`. An isotopy of `S`
squeezed in the same way does not move the points near the bottom and the top.

## Main definitions

* `RibbonGraphB.middleThird`: the map `(p, h) ↦ (p, h / 3 + 1 / 3)`.
* `RibbonGraphB.SurfaceFigure.padded`: a figure squeezed and padded with segments.
* `RibbonGraphB.padHeight`: an increasing height that is the identity near `0` and `1` and the
  squeeze on a middle interval.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_padding_family`: a family of stages from a diagram to its
  padding, fixed near the bottom and the top.
* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_padded`: padding gives an isomorphic diagram.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {C : Type u} [Category.{v} C]

/-- The map `(p, h) ↦ (p, h / 3 + 1 / 3)` onto the middle third. -/
def middleThird (y : M × ℝ) : M × ℝ :=
  (y.1, y.2 / 3 + 1 / 3)

/-- A figure squeezed to the middle third, with vertical segments over the boundaries `A` below
and `B` above. -/
def SurfaceFigure.padded {U : Opens M} (T : SurfaceFigure M C)
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : SurfaceFigure M C :=
  T.mapSpace middleThird ⊔ (A.segments (Ico 0 (1 / 3)) ⊔ B.segments (Ioc (2 / 3) 1))

/-- The height that is the identity near `0` and near `1` and `h / 3 + 1 / 3` on the interval
`[ε / 2, 1 - ε / 2]`. -/
def padHeight (ε : ℝ) (h : ℝ) : ℝ :=
  h + Real.smoothTransition (4 * h / ε - 1) * Real.smoothTransition (4 * (1 - h) / ε - 1) *
    (1 / 3 - 2 * h / 3)

/-- The padding height is smooth. -/
theorem contDiff_padHeight (ε : ℝ) : ContDiff ℝ ∞ (padHeight ε) :=
  contDiff_id.add (((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const ε).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const ε).sub
        contDiff_const))).mul
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const 3)))

variable {ε : ℝ}

/-- In the middle the padding height is the squeeze. -/
theorem padHeight_of_mem (hε : 0 < ε) {h : ℝ} (hh : h ∈ Icc (ε / 2) (1 - ε / 2)) :
    padHeight ε h = h / 3 + 1 / 3 := by
  rw [padHeight, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith [hh.2]
  · rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith [hh.1]

/-- Near the ends the padding height is the identity. -/
theorem padHeight_of_notMem (hε : 0 < ε) {h : ℝ} (hh : h ≤ ε / 4 ∨ 1 - ε / 4 ≤ h) :
    padHeight ε h = h := by
  rcases hh with hh | hh
  · rw [padHeight, Real.smoothTransition.zero_of_nonpos (x := 4 * h / ε - 1)]
    · ring
    · rw [sub_nonpos, div_le_iff₀ hε]
      linarith
  · rw [padHeight, Real.smoothTransition.zero_of_nonpos (x := 4 * (1 - h) / ε - 1)]
    · ring
    · rw [sub_nonpos, div_le_iff₀ hε]
      linarith

/-- The padding height increases. -/
theorem deriv_padHeight_pos (hε : 0 < ε) (hε' : ε < 1 / 2) (h : ℝ) :
    0 < deriv (padHeight ε) h := by
  set a : ℝ → ℝ := fun h => Real.smoothTransition (4 * h / ε - 1) with ha
  set b : ℝ → ℝ := fun h => Real.smoothTransition (4 * (1 - h) / ε - 1) with hb
  have had : DifferentiableAt ℝ a h :=
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul contDiff_id).div_const ε).sub contDiff_const)).differentiable
      (by simp) h
  have hbd : DifferentiableAt ℝ b h :=
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const ε).sub
        contDiff_const)).differentiable (by simp) h
  have ha' : 0 ≤ deriv a h := Monotone.deriv_nonneg (fun u v huv =>
    Real.smoothTransition.monotone (by gcongr))
  have hb' : deriv b h ≤ 0 := Antitone.deriv_nonpos (fun u v huv =>
    Real.smoothTransition.monotone (by gcongr))
  have ha01 : a h ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb01 : b h ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hd : HasDerivAt (padHeight ε) (1 + ((deriv a h * b h + a h * deriv b h) *
      (1 / 3 - 2 * h / 3) + a h * b h * -(2 * 1 / 3))) h :=
    (hasDerivAt_id h).add ((had.hasDerivAt.mul hbd.hasDerivAt).mul
      ((((hasDerivAt_id h).const_mul 2).div_const 3).const_sub (1 / 3)))
  rw [hd.deriv]
  -- one of the transitions stands still wherever it would lower the height
  have hzero : (1 / 2 ≤ h → deriv a h = 0) ∧ (h ≤ 1 / 2 → deriv b h = 0) := by
    refine ⟨fun hh => ?_, fun hh => ?_⟩
    · refine (Filter.EventuallyEq.deriv_eq (x := h) (f := fun _ => (1 : ℝ)) ?_).trans
        (deriv_const h 1)
      filter_upwards [eventually_gt_nhds (show ε / 2 < h by linarith)] with u hu
      exact Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith)
    · refine (Filter.EventuallyEq.deriv_eq (x := h) (f := fun _ => (1 : ℝ)) ?_).trans
        (deriv_const h 1)
      filter_upwards [eventually_lt_nhds (show h < 1 - ε / 2 by linarith)] with u hu
      exact Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith)
  have h1 : 0 ≤ deriv a h * b h * (1 / 3 - 2 * h / 3) := by
    rcases le_total (1 / 2) h with hh | hh
    · simp [hzero.1 hh]
    · exact mul_nonneg (mul_nonneg ha' hb01.1) (by linarith)
  have h2 : 0 ≤ a h * deriv b h * (1 / 3 - 2 * h / 3) := by
    rcases le_total h (1 / 2) with hh | hh
    · simp [hzero.2 hh]
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha01.1 hb')
        (by linarith)
  nlinarith [mul_le_one₀ ha01.2 hb01.1 hb01.2]

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- A smooth family of height maps, fixed near the bottom and the top, moves a diagram through
isomorphic ones to its figure padded. -/
theorem SurfaceDiagram.exists_padding_family [T2Space M] (S : SurfaceDiagram U A B) :
    ∃ Θ : ℝ → M × ℝ → M × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × M × ℝ => Θ z.1 z.2) ∧
      (∀ x, Θ 0 x = x) ∧
      (∀ top, ∀ a ∈ (if top then B else A).pts,
        ∀ᶠ x in 𝓝 ((a.1.proj, level top) : M × ℝ), ∀ σ, Θ σ x = x) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, Injective (Θ σ) ∧
        ∃ P : SurfaceDiagram U A B, S.SpaceIsotopic P ∧ P.figure = S.figure.mapSpace (Θ σ)) ∧
      S.figure.mapSpace (Θ 1) = S.figure.padded A B := by
  obtain ⟨ε, hε, hε', hend, hpl⟩ := S.exists_end_collar
  set Θ : ℝ → M × ℝ → M × ℝ := fun σ y => (y.1, (1 - σ) * y.2 + σ * padHeight ε y.2) with hΘ
  have hφd : Differentiable ℝ (padHeight ε) := (contDiff_padHeight ε).differentiable (by simp)
  have hφ0 : padHeight ε 0 = 0 := padHeight_of_notMem hε (Or.inl (by linarith))
  have hφ1 : padHeight ε 1 = 1 := padHeight_of_notMem hε (Or.inr (by linarith))
  have hmono : ∀ σ ∈ Icc (0 : ℝ) 1,
      StrictMono fun h => (1 - σ) * h + σ * padHeight ε h := by
    intro σ hσ
    refine strictMono_of_deriv_pos fun h => ?_
    rw [deriv_fun_add (differentiableAt_fun_id.const_mul _) ((hφd h).const_mul σ),
      deriv_const_mul _ differentiableAt_fun_id, deriv_const_mul _ (hφd h), deriv_id'', mul_one]
    rcases hσ.2.eq_or_lt with rfl | hlt
    · simpa using deriv_padHeight_pos hε hε' h
    · exact add_pos_of_pos_of_nonneg (by linarith)
        (mul_nonneg hσ.1 (deriv_padHeight_pos hε hε' h).le)
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => Θ z.1 z.2) :=
    (contMDiff_fst.comp contMDiff_snd).prodMk
      (((contMDiff_const.sub contMDiff_fst).mul (contMDiff_snd.comp contMDiff_snd)).add
        (contMDiff_fst.mul ((contDiff_padHeight ε).contMDiff.comp
          (contMDiff_snd.comp contMDiff_snd))))
  have hd : ∀ σ (y : M × ℝ) v, spaceMapDeriv (Θ σ) y v = (v.1, v.2.1,
      deriv (fun h => (1 - σ) * h + σ * padHeight ε h) y.2 * v.2.2) := fun σ y v =>
    spaceMapCLM_height (φ := fun h => (1 - σ) * h + σ * padHeight ε h)
      ((differentiableAt_fun_id.const_mul _).add ((hφd _).const_mul σ)) v
  have hdpos : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ h,
      0 < deriv (fun h => (1 - σ) * h + σ * padHeight ε h) h := by
    intro σ hσ h
    rw [deriv_fun_add (differentiableAt_fun_id.const_mul _) ((hφd h).const_mul σ),
      deriv_const_mul _ differentiableAt_fun_id, deriv_const_mul _ (hφd h), deriv_id'', mul_one]
    rcases hσ.2.eq_or_lt with rfl | hlt
    · simpa using deriv_padHeight_pos hε hε' h
    · exact add_pos_of_pos_of_nonneg (by linarith)
        (mul_nonneg hσ.1 (deriv_padHeight_pos hε hε' h).le)
  have hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((a.1.proj, level top) : M × ℝ), ∀ σ, Θ σ x = x := fun top a _ => by
    have hev : ∀ᶠ h in 𝓝 (level top), padHeight ε h = h := by
      cases top
      · exact (eventually_le_nhds (show (0 : ℝ) < ε / 4 by linarith)).mono
          fun h hh => padHeight_of_notMem hε (Or.inl hh)
      · exact (eventually_ge_nhds (show 1 - ε / 4 < (1 : ℝ) by linarith)).mono
          fun h hh => padHeight_of_notMem hε (Or.inr hh)
    filter_upwards [(continuousAt_snd.tendsto (x := ((a.1.proj, level top) : M × ℝ))).eventually
      hev] with x hx σ
    simp only [hΘ, hx]
    exact Prod.ext rfl (by ring)
  have hinj : ∀ σ ∈ Icc (0 : ℝ) 1, Injective (Θ σ) := fun σ hσ x y h =>
    Prod.ext (congrArg Prod.fst h :) ((hmono σ hσ).injective (congrArg Prod.snd h :))
  refine ⟨Θ, hsm, fun x => by simp [hΘ], hface, fun σ hσ => ⟨hinj σ hσ, ?_⟩, ?_⟩
  · have hI : ∀ s ∈ Icc (0 : ℝ) 1, σ * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨mul_nonneg hσ.1 hs.1, mul_le_one₀ hσ.2 hs.1 hs.2⟩
    obtain ⟨P, hP, hPf⟩ := S.exists_isomorphic_of_motion (F := fun s => Θ (σ * s)) (W := univ)
      isOpen_univ (subset_univ _)
      (hsm.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)).contMDiffOn
      (fun x _ => by simp [hΘ]) (fun s hs => (hinj _ (hI s hs)).injOn)
      (fun s hs x _ => by
        simp only [hd, det3]
        have := hdpos _ (hI s hs) x.2
        linarith)
      (fun s hs c q hq => by
        simp only [hd]
        exact mul_pos (hdpos _ (hI s hs) _) (S.plaque_upward c q hq))
      (fun s hs x _ h1 h2 => by
        refine ⟨h1, ?_, ?_⟩
        · have := hmono _ (hI s hs) h2.1
          simpa [hΘ, hφ0] using this
        · have := hmono _ (hI s hs) h2.2
          simpa [hΘ, hφ1] using this)
      (fun top a ha => (hface top a ha).mono fun x hx s => hx _)
    exact ⟨P, hP, by simpa using hPf⟩
  -- the figure is its middle part and two segments
  set mid : SurfaceFigure M C :=
    ({z | z ∈ S.figure.1 ∧ z.1.2 ∈ Ioo (ε / 2) (1 - ε / 2)}, S.figure.2) with hmid
  have hsplit : S.figure = mid ⊔ (A.segments (Icc 0 ε) ⊔ B.segments (Icc (1 - ε) 1)) := by
    refine Prod.ext ?_ ?_
    swap
    · show S.figure.2 = S.figure.2 ∪ (∅ ∪ ∅)
      rw [union_empty, union_empty]
    ext z
    constructor
    · intro hz
      have hI := S.snd_mem_Icc_of_mem_support (S.fst_mem_support_of_mem_figure hz)
      by_cases h : z.1.2 ∈ Ioo (ε / 2) (1 - ε / 2)
      · exact Or.inl ⟨hz, h⟩
      · rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
        rcases h with h | h
        · obtain ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩ := (hend false z (by
            simp only [level, Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg hI.1]
            linarith)).1 hz
          exact Or.inr (Or.inl ⟨a, ha, t, ⟨hI.1, le_trans h (by linarith)⟩, x, hx, y, hy, w, rfl⟩)
        · obtain ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩ := (hend true z (by
            simp only [level, if_true]
            rw [abs_le]
            constructor <;> linarith [hI.2])).1 hz
          exact Or.inr (Or.inr ⟨a, ha, t, ⟨le_trans (by linarith) h, hI.2⟩, x, hx, y, hy, w, rfl⟩)
    · rintro (⟨hz, -⟩ | ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ | ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩)
      · exact hz
      · exact (hend false _ (by
          simp only [level, Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg ht.1]
          exact ht.2)).2 ⟨a, ha, t, ⟨ht.1, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩
      · exact (hend true _ (by
          simp only [level, if_true]
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2])).2
          ⟨a, ha, t, ⟨by linarith [ht.1], ht.2⟩, x, hx, y, hy, w, rfl⟩
  have hΘ1 : Θ 1 = fun y : M × ℝ => (y.1, padHeight ε y.2) := by
    funext y
    simp [hΘ]
  have hmidΘ : mid.mapSpace (Θ 1) = mid.mapSpace middleThird := by
    refine SurfaceFigure.mapSpace_congr _ (fun z hz => ?_) fun w hw q => ?_
    · filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz.2] with y hy
      exact hΘ1 ▸ Prod.ext rfl (padHeight_of_mem hε (Ioo_subset_Icc_self hy))
    · have h := hpl w hw q
      exact hΘ1 ▸ Prod.ext rfl (padHeight_of_mem hε ⟨by linarith [h.1], by linarith [h.2]⟩)
  have himg : ∀ {φ : ℝ → ℝ}, Continuous φ → StrictMono φ → ∀ u w,
      φ '' Icc u w = Icc (φ u) (φ w) := fun hc hm u w => hc.image_Icc_of_strictMono hm
  have hseg : ∀ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (u w : ℝ) {φ : ℝ → ℝ}
      (_ : Differentiable ℝ φ) (_ : ∀ t, 0 < deriv φ t),
      (X.segments (Icc u w)).mapSpace (fun y : M × ℝ => (y.1, φ y.2)) =
        X.segments (Icc (φ u) (φ w)) := fun X u w φ hd' hp => by
    rw [← himg hd'.continuous (strictMono_of_deriv_pos hp) u w,
      ← X.segments_across_height hd' fun t _ => hp t]
    rfl
  have hι : Differentiable ℝ fun h : ℝ => h / 3 + 1 / 3 :=
    (differentiable_id.div_const 3).add_const _
  have hιpos : ∀ t, 0 < deriv (fun h : ℝ => h / 3 + 1 / 3) t := fun t => by simp
  have hs3 : ∀ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (u w : ℝ),
      (X.segments (Icc u w)).mapSpace middleThird =
        X.segments (Icc (u / 3 + 1 / 3) (w / 3 + 1 / 3)) := fun X u w => hseg X u w hι hιpos
  have hφ : ∀ h ∈ ({ε, 1 - ε} : Set ℝ), padHeight ε h = h / 3 + 1 / 3 := fun h hh =>
    padHeight_of_mem hε (by rcases hh with rfl | rfl <;> constructor <;> linarith)
  rw [SurfaceFigure.padded]
  nth_rw 2 [hsplit]
  nth_rw 1 [hsplit]
  rw [SurfaceFigure.mapSpace_sup, SurfaceFigure.mapSpace_sup, SurfaceFigure.mapSpace_sup,
    SurfaceFigure.mapSpace_sup, hmidΘ, hΘ1, hseg A 0 ε hφd (deriv_padHeight_pos hε hε'),
    hseg B (1 - ε) 1 hφd (deriv_padHeight_pos hε hε'), hs3, hs3, hφ0, hφ1,
    hφ ε (Or.inl rfl), hφ (1 - ε) (Or.inr rfl), zero_div, zero_add,
    show (1 : ℝ) / 3 + 1 / 3 = 2 / 3 by norm_num, sup_assoc, sup_sup_sup_comm,
    ← A.segments_union, ← B.segments_union, union_comm (Icc (1 / 3 : ℝ) _),
    Ico_union_Icc_eq_Icc (by norm_num) (by linarith),
    Icc_union_Ioc_eq_Icc (by linarith) (by norm_num)]

/-- **Padding.** A diagram is isomorphic to one whose figure is its figure padded. -/
theorem SurfaceDiagram.exists_isomorphic_padded [T2Space M] (S : SurfaceDiagram U A B) :
    ∃ P : SurfaceDiagram U A B, S.SpaceIsotopic P ∧ P.figure = S.figure.padded A B := by
  obtain ⟨Θ, -, -, -, hstage, hpad⟩ := S.exists_padding_family
  obtain ⟨P, hP, hPf⟩ := (hstage 1 ⟨zero_le_one, le_rfl⟩).2
  exact ⟨P, hP, hPf.trans hpad⟩

end RibbonGraphB

end
