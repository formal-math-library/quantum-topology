/-
Diagrams moved along the second coordinate of the square by a function of the point.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal

/-!
# Shifted diagrams

A diagram is shifted by a smooth function `Δ` of space when every point `(x, y, t)` of it goes to
`(x, y + Δ, t)`.  If the shifts by all fractions of `Δ` keep the diagram embedded in the cube and
`Δ` is constant near its boundary points, the shifted diagram is a diagram between the shifted
boundaries; if moreover `Δ` vanishes there, it has the value of the diagram.

## Main definitions

* `RibbonGraphB.shiftMap`: the map of space.
* `RibbonGraphB.Diagram.IsShiftable`, `RibbonGraphB.Diagram.shift`: the shifted diagram.

## Main results

* `RibbonGraphB.Diagram.figure_shift`: its figure.
* `RibbonGraphB.Diagram.IsShiftable.presentedVal_eq`: its value.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The shift of space along the second coordinate by a function of the point. -/
def shiftMap (Δ : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 + Δ p, p.2.2)

/-- A shift by a smooth function is smooth. -/
theorem contDiff_shiftMap {Δ : ℝ × ℝ × ℝ → ℝ} (hΔ : ContDiff ℝ ∞ Δ) :
    ContDiff ℝ ∞ (shiftMap Δ) :=
  contDiff_fst.prodMk ((contDiff_snd.fst.add hΔ).prodMk contDiff_snd.snd)

/-- The derivative of a shift. -/
theorem fderiv_shiftMap {Δ : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hΔ : DifferentiableAt ℝ Δ p)
    (w : ℝ × ℝ × ℝ) :
    fderiv ℝ (shiftMap Δ) p w = (w.1, w.2.1 + fderiv ℝ Δ p w, w.2.2) := by
  have h : HasFDerivAt (shiftMap Δ) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        fderiv ℝ Δ p).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    hasFDerivAt_fst.prodMk ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.add hΔ.hasFDerivAt).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
  rw [h.fderiv]
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A point of a boundary shifted along the second coordinate, on the face `top`. -/
def shiftPt (Δ : ℝ × ℝ × ℝ → ℝ) (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((a.1.1, a.1.2 + Δ (a.1.1, a.1.2, level top)), a.2)

namespace Diagram

variable {A B A' B' : Boundary C}

/-- **The diagram can be shifted by `Δ`**: the shifts by the fractions of `Δ` are injective on it
and keep it in the cube, they keep the velocity and the framing of each ribbon independent, `Δ`
is stationary on the coupons and constant near the boundary points. -/
structure IsShiftable (D : Diagram A B) (Δ : ℝ × ℝ × ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  smooth : ContDiff ℝ ∞ Δ
  /-- The shifted points lie over the open square. -/
  mem_Ioo : ∀ p ∈ D.support, p.2.1 + Δ p ∈ Ioo (0 : ℝ) 1
  /-- The shifts by fractions are injective on the diagram. -/
  injOn : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (shiftMap fun p => u * Δ p) D.support
  /-- On the ribbons the function is stationary, or the tangent and the framing are independent
  seen along the direction of the shift. -/
  strand : ∀ z ∈ D.figure.1, fderiv ℝ Δ z.1 = 0 ∨
    z.2.1.1 * z.2.2.1.2.2 - z.2.1.2.2 * z.2.2.1.1 ≠ 0
  /-- On the coupons the function is stationary. -/
  plaque : ∀ c, ∀ q ∈ unitSquare, fderiv ℝ Δ (D.plaque c q) = 0
  /-- Near the boundary points the function is constant. -/
  face : ∀ top, ∀ a ∈ (if top then B else A).pts,
    ∀ᶠ p in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), Δ p = Δ (a.1.1, a.1.2, level top)

variable {D : Diagram A B} {Δ : ℝ × ℝ × ℝ → ℝ}

namespace IsShiftable

/-- A diagram that can be shifted can be shifted by fractions of the function. -/
theorem smul (h : D.IsShiftable Δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.IsShiftable fun p => u * Δ p where
  smooth := contDiff_const.mul h.smooth
  mem_Ioo p hp := by
    have h0 := (D.mem_openSquare_and_mem_Icc_of_mem_support hp).1.2
    simpa [smul_eq_mul] using (convex_Ioo (0 : ℝ) 1).add_smul_mem h0 (h.mem_Ioo p hp) hu
  injOn w hw := by
    simpa only [mul_assoc] using h.injOn (w * u) ⟨mul_nonneg hw.1 hu.1, mul_le_one₀ hw.2 hu.1 hu.2⟩
  strand z hz := (h.strand z hz).imp_left fun e => by
    rw [fderiv_const_mul (h.smooth.differentiable (by simp) _), e, smul_zero]
  plaque c q hq := by
    rw [fderiv_const_mul (h.smooth.differentiable (by simp) _), h.plaque c q hq, smul_zero]
  face top a ha := (h.face top a ha).mono fun p e => by rw [e]

variable (h : D.IsShiftable Δ)
include h

/-- The shift is injective on the diagram. -/
theorem injOn_shiftMap : InjOn (shiftMap Δ) D.support := by
  simpa only [one_mul] using h.injOn 1 ⟨zero_le_one, le_rfl⟩

/-- Points of the diagram in the open cube stay there. -/
theorem mem_openCube {p : ℝ × ℝ × ℝ} (hp : p ∈ D.support) (hc : p ∈ openCube) :
    shiftMap Δ p ∈ openCube :=
  ⟨⟨hc.1.1, h.mem_Ioo p hp⟩, hc.2⟩

/-- The shift keeps the velocity and the framing of a ribbon independent. -/
theorem independent (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![fderiv ℝ (shiftMap Δ) (D.strand r s) (deriv (D.strand r) s),
      fderiv ℝ (shiftMap Δ) (D.strand r s) (D.framing r s)] := by
  refine D.linearIndependent_of_figure (L := fderiv ℝ (shiftMap Δ)) (fun z hz => ?_) r hs
  have hd := h.smooth.differentiable (by simp) z.1
  rw [fderiv_shiftMap hd, fderiv_shiftMap hd]
  rcases h.strand z hz with e | hne
  · obtain ⟨r', s', hs', a, ha, b, hb, c, rfl⟩ := hz
    rw [e]
    simp only [zero_apply, add_zero]
    have h0 := LinearIndependent.pair_iff.1 (D.framing_independent r' s' hs')
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    obtain ⟨h1, h2⟩ := h0 (x * (a * outward (D.graph.dir r')) + y * c) (y * b) (by
      simp only [Prod.mk.eta] at hxy
      rw [← hxy]
      module)
    obtain rfl : y = 0 := (mul_eq_zero.1 h2).resolve_right hb.ne'
    rw [zero_mul, add_zero] at h1
    exact ⟨(mul_eq_zero.1 h1).resolve_right (mul_ne_zero ha.ne' (outward_ne_zero _)), rfl⟩
  · refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h1 := congrArg Prod.fst hxy
    have h3 := congrArg (fun w => w.2.2) hxy
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
      Prod.snd_zero, smul_eq_mul] at h1 h3
    exact ⟨(mul_eq_zero.1 (by linear_combination z.2.2.1.2.2 * h1 - z.2.2.1.1 * h3 :
        x * (z.2.1.1 * z.2.2.1.2.2 - z.2.1.2.2 * z.2.2.1.1) = 0)).resolve_right hne,
      (mul_eq_zero.1 (by linear_combination z.2.1.1 * h3 - z.2.1.2.2 * h1 :
        y * (z.2.1.1 * z.2.2.1.2.2 - z.2.1.2.2 * z.2.2.1.1) = 0)).resolve_right hne⟩

/-- On a coupon the shift has the derivative of a translation. -/
theorem fderiv_plaque (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (w : ℝ × ℝ × ℝ) : fderiv ℝ (shiftMap Δ) (D.plaque c q) w = w := by
  rw [fderiv_shiftMap (h.smooth.differentiable (by simp) _), h.plaque c q hq]
  simp

end IsShiftable

/-- A curve ending vertically at a point near which the shift is constant ends vertically at
the shifted point. -/
theorem _root_.RibbonGraphB.IsVerticalEnd.shift {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool}
    {p w : ℝ × ℝ} {Δ : ℝ × ℝ × ℝ → ℝ} (hΔ : Differentiable ℝ Δ) (hγ : Continuous γ)
    (hid : ∀ᶠ q in 𝓝 ((p.1, p.2, level top) : ℝ × ℝ × ℝ), Δ q = Δ (p.1, p.2, level top))
    (h : IsVerticalEnd γ ν e top p w) :
    IsVerticalEnd (fun s => shiftMap Δ (γ s))
      (fun s => fderiv ℝ (shiftMap Δ) (γ s) (ν s)) e top
      (p.1, p.2 + Δ (p.1, p.2, level top)) w := by
  obtain ⟨h1, h2, h3⟩ := h
  have hid' : ∀ᶠ q in 𝓝 ((p.1, p.2, level top) : ℝ × ℝ × ℝ),
      Δ q = Δ (p.1, p.2, level top) ∧ ∀ x, fderiv ℝ (shiftMap Δ) q x = x := by
    filter_upwards [hid.eventually_nhds] with q hq
    refine ⟨hq.self_of_nhds, fun x => ?_⟩
    have hq' : Δ =ᶠ[𝓝 q] fun _ => Δ (p.1, p.2, level top) := hq
    rw [fderiv_shiftMap (hΔ q), hq'.fderiv_eq]
    simp
  have hlim : Filter.Tendsto γ (𝓝[Icc 0 1] (level e)) (𝓝 (p.1, p.2, level top)) := by
    rw [← h1]
    exact hγ.continuousAt.mono_left nhdsWithin_le_nhds
  have h0 := hid'.self_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · show shiftMap Δ (γ (level e)) = _
    rw [h1]
    rfl
  · show fderiv ℝ (shiftMap Δ) (γ (level e)) (ν (level e)) = _
    rw [h1, h0.2, h2]
  · filter_upwards [h3, hlim.eventually hid'] with s hs hs'
    refine ⟨hs.1, ?_, ?_⟩
    · show (γ s).2.1 + Δ (γ s) = _
      rw [hs.2.1, hs'.1]
    · show fderiv ℝ (shiftMap Δ) (γ s) (ν s) =
        fderiv ℝ (shiftMap Δ) (γ (level e)) (ν (level e))
      rw [hs'.2, hs.2.2, h1, h0.2]

/-- **The shifted diagram**, between the shifted boundaries. -/
def shift (D : Diagram A B) {Δ : ℝ × ℝ × ℝ → ℝ} (h : D.IsShiftable Δ)
    (hA : A'.pts = shiftPt Δ false '' A.pts) (hB : B'.pts = shiftPt Δ true '' B.pts) :
    Diagram A' B' where
  graph := D.graph
  colouring := D.colouring
  strand r s := shiftMap Δ (D.strand r s)
  framing r s := fderiv ℝ (shiftMap Δ) (D.strand r s) (D.framing r s)
  plaque c q := shiftMap Δ (D.plaque c q)
  boundary_covered top a ha := by
    have ha' : ∃ a₀ ∈ (if top then B else A).pts, a = shiftPt Δ top a₀ := by
      cases top
      · rw [if_neg Bool.false_ne_true, hA] at ha
        obtain ⟨a₀, h₀, rfl⟩ := ha
        exact ⟨a₀, by rwa [if_neg Bool.false_ne_true], rfl⟩
      · rw [if_pos rfl, hB] at ha
        obtain ⟨a₀, h₀, rfl⟩ := ha
        exact ⟨a₀, by rwa [if_pos rfl], rfl⟩
    obtain ⟨a₀, h₀, rfl⟩ := ha'
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a₀ h₀
    exact ⟨b, hb, by rw [hb']; rfl⟩
  plaque_upward c q hq := by
    rw [fderiv_comp_space ((contDiff_shiftMap h.smooth).differentiable (by simp) _)
      ((D.plaque_contDiff c).differentiable (by simp) _), h.fderiv_plaque c hq]
    exact D.plaque_upward c q hq
  strand_contDiff r := (contDiff_shiftMap h.smooth).comp (D.strand_contDiff r)
  framing_contDiff r :=
    contDiff_fderiv_comp_apply (contDiff_shiftMap h.smooth) (D.strand_contDiff r)
      (D.framing_contDiff r)
  plaque_contDiff c := (contDiff_shiftMap h.smooth).comp (D.plaque_contDiff c)
  framing_independent r s hs := by
    rw [deriv_comp_space ((contDiff_shiftMap h.smooth).differentiable (by simp) _)
      ((D.strand_contDiff r).differentiable (by simp) _)]
    exact h.independent r hs
  plaque_immersion c q hq := by
    intro x y hxy
    rw [fderiv_comp_space ((contDiff_shiftMap h.smooth).differentiable (by simp) _)
      ((D.plaque_contDiff c).differentiable (by simp) _),
      fderiv_comp_space ((contDiff_shiftMap h.smooth).differentiable (by simp) _)
      ((D.plaque_contDiff c).differentiable (by simp) _), h.fderiv_plaque c hq,
      h.fderiv_plaque c hq] at hxy
    exact D.plaque_immersion c q hq hxy
  annular_periodic r hr :=
    ⟨fun s => by simp only [(D.annular_periodic r hr).1 s],
      fun s => by simp only [(D.annular_periodic r hr).1 s, (D.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' e :=
    D.strand_injective r r' s s' hs hs'
      (h.injOn_shiftMap (D.strand_mem_support r hs) (D.strand_mem_support r' hs') e)
  plaque_injective c c' q q' hq hq' e :=
    D.plaque_injective c c' q q' hq hq'
      (h.injOn_shiftMap (D.plaque_mem_support c hq) (D.plaque_mem_support c' hq') e)
  strand_plaque r c s q hs hq e :=
    D.strand_plaque r c s q hs hq
      (h.injOn_shiftMap (D.strand_mem_support r hs) (D.plaque_mem_support c hq) e)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    have hx := h2 x (List.of_mem_zip hbx).2
    refine (h3.2 hbx).mapSpace ((contDiff_shiftMap h.smooth).differentiable (by simp)) ?_
      ((D.strand_contDiff b.1).differentiable (by simp))
      ((D.plaque_contDiff c).differentiable (by simp))
    rw [h.fderiv_plaque c ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩,
      h.fderiv_plaque c ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩,
      h.fderiv_plaque c ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩]
    simp [det3]
  strand_mem_openCube r s hs hfree :=
    h.mem_openCube (D.strand_mem_support r hs) (D.strand_mem_openCube r s hs hfree)
  plaque_mem_openCube c q hq :=
    h.mem_openCube (D.plaque_mem_support c hq) (D.plaque_mem_openCube c q hq)
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    refine ⟨top, shiftPt Δ top a, ?_, h1, h2,
      h3.shift (h.smooth.differentiable (by simp)) (D.strand_contDiff b.1).continuous
        (h.face top a ha)⟩
    cases top
    · rw [if_neg Bool.false_ne_true] at ha ⊢
      rw [hA]
      exact mem_image_of_mem _ ha
    · rw [if_pos rfl] at ha ⊢
      rw [hB]
      exact mem_image_of_mem _ ha

/-- **The figure of the shifted diagram** is the shifted figure. -/
theorem figure_shift (h : D.IsShiftable Δ) (hA : A'.pts = shiftPt Δ false '' A.pts)
    (hB : B'.pts = shiftPt Δ true '' B.pts) :
    (D.shift h hA hB).figure = D.figure.map (shiftMap Δ) := by
  have hΘ : Differentiable ℝ (shiftMap Δ) := (contDiff_shiftMap h.smooth).differentiable (by simp)
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, Figure.map, strandFigure, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [shift, map_add, map_smul]
      rw [deriv_comp_space (hΘ _) ((D.strand_contDiff r).differentiable (by simp) _)]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [shift, map_add, map_smul]
      rw [deriv_comp_space (hΘ _) ((D.strand_contDiff r).differentiable (by simp) _)]
  · show (D.shift h hA hB).couponFigure = _
    simp only [figure, Figure.map, couponFigure]
    rw [← range_comp]
    rfl

/-- **A shift that rests at the boundary keeps the value.** -/
theorem IsShiftable.presentedVal_eq {V : Type u} [Category.{v} V] [Preadditive V]
    [MonoidalCategory V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
    {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) {A B : Boundary V} (hA : A.IsCentred)
    (hB : B.IsCentred) {D : Diagram A B} (h : D.IsShiftable Δ)
    (h0 : ∀ top, ∀ a ∈ (if top then B else A).pts, Δ (a.1.1, a.1.2, level top) = 0)
    {E : Diagram A B} (hE : E.figure = D.figure.map (shiftMap Δ)) :
    E.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  have hpts : ∀ (top : Bool) (u : ℝ), (if top then B else A).pts =
      shiftPt (fun p => u * Δ p) top '' (if top then B else A).pts := fun top u => by
    refine ((image_congr fun a ha => ?_).trans (image_id _)).symm
    simp only [shiftPt, h0 top a ha, mul_zero, add_zero]
    rfl
  let S : ∀ u ∈ Icc (0 : ℝ) 1, Diagram A B := fun u hu =>
    D.shift (h.smul hu) (hpts false u) (hpts true u)
  have key : (S 0 (left_mem_Icc.2 zero_le_one)).IsDeformableTo
      (S 1 (right_mem_Icc.2 zero_le_one)) := by
    refine Relation.EqvGen.rel _ _ (Or.inr ⟨fun r z => shiftMap (fun p => z.1 * Δ p) (D.strand r z.2),
      fun r z => ((D.framing r z.2).1, (D.framing r z.2).2.1 +
        z.1 * fderiv ℝ Δ (D.strand r z.2) (D.framing r z.2), (D.framing r z.2).2.2),
      fun c z => shiftMap (fun p => z.1 * Δ p) (D.plaque c z.2), fun r => ?_, fun r => ?_,
      fun c => ?_, fun t ht => ⟨S t ht, ?_⟩, ?_, ?_⟩)
    · have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => D.strand r z.2 :=
        (D.strand_contDiff r).comp contDiff_snd
      exact (hs.fst.prodMk ((hs.snd.fst.add (contDiff_fst.mul (h.smooth.comp hs))).prodMk
        hs.snd.snd)).contDiffOn
    · have hf : ContDiff ℝ ∞ fun z : ℝ × ℝ => D.framing r z.2 :=
        (D.framing_contDiff r).comp contDiff_snd
      exact (hf.fst.prodMk ((hf.snd.fst.add (contDiff_fst.mul
        (((h.smooth.fderiv_right (m := ∞) (by simp)).comp
          ((D.strand_contDiff r).comp contDiff_snd)).clm_apply hf))).prodMk
        hf.snd.snd)).contDiffOn
    · have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => D.plaque c z.2 :=
        (D.plaque_contDiff c).comp contDiff_snd
      exact (hs.fst.prodMk ((hs.snd.fst.add (contDiff_fst.mul (h.smooth.comp hs))).prodMk
        hs.snd.snd)).contDiffOn
    all_goals
      simp only [data, S, shift]
      congr 1
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun r => funext fun s => ?_) rfl))
      have hd := h.smooth.differentiable (by simp) (D.strand r s)
      show fderiv ℝ (shiftMap _) (D.strand r s) (D.framing r s) = _
      rw [fderiv_shiftMap (hd.const_mul _), fderiv_const_mul hd]
      rfl
  have hD : (S 0 (left_mem_Icc.2 zero_le_one)).figure = D.figure := by
    rw [figure_shift, show shiftMap (fun p => (0 : ℝ) * Δ p) = id from
      funext fun p => by simp [shiftMap], Figure.map_id]
  have hE' : E.figure = (S 1 (right_mem_Icc.2 zero_le_one)).figure := by
    rw [hE, figure_shift, show (fun p => (1 : ℝ) * Δ p) = Δ from funext fun p => one_mul _]
  rw [presentedVal_eq_of_figure_eq hθ hA hB hE', ← key.presentedVal_eq hθ hA hB,
    presentedVal_eq_of_figure_eq hθ hA hB hD]

end Diagram

end RibbonGraphB

end
