/-
The classes of the tangles of the drawings of elementary expressions without coupons.
-/
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Words
import Canon.Lemmas.RibbonGraph.EvalLaws.Monotone
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeColours
import Canon.Lemmas.RibbonGraph.TangleBridge.Stack
import Canon.Lemmas.RibbonGraph.TangleBridge.Braid
import Canon.Lemmas.RibbonGraph.TangleBridge.Tensor
import Canon.Lemmas.Tangle.FramedXShear
import Canon.Lemmas.Tangle.ProductFreeIsotopy

/-!
# The tangles of the drawings of rebracketings and arcs

A rebracketing is drawn by ribbons that slide in the plane of the centres, so its tangles have
the class of vertical strands; the arcs of a cup and of a cap are, rotated into the box of
tangles, the arches of the framed cup and of the framed cap.

* `RibbonDiagramB.isClassOf_strands_struct`, `RibbonDiagramB.isTangle_cup`,
  `RibbonDiagramB.isTangle_cap`: the tangles of the drawings.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of a row keep the plane of the centres and the first coordinate direction. -/
theorem places_centre : ∀ (X : FreeMonoidalCategory (C × Bool)), ∀ m ∈ places X,
    (m.app (1 / 2, 1 / 2)).1 = 1 / 2 ∧ m.lin (1, 0) = (1, 0) := by
  intro X
  induction X with
  | of a => simp [places]
  | unit => simp [places]
  | tensor X Y ihX ihY =>
    intro m hm
    rw [places, List.mem_append, List.mem_map, List.mem_map] at hm
    rcases hm with ⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩
    · obtain ⟨h1, h2⟩ := ihX m' hm'
      rw [Block.app_comp, Block.lin_comp, h2]
      simpa [Block.lHalf, Block.app_rect, Block.lin_rect] using h1
    · obtain ⟨h1, h2⟩ := ihY m' hm'
      rw [Block.app_comp, Block.lin_comp, h2]
      simpa [Block.rHalf, Block.app_rect, Block.lin_rect] using h1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A place on the way from one place to another keeps the plane of the centres and the first
coordinate direction. -/
theorem slide_centre {m m' : Block} (h : (m.app (1 / 2, 1 / 2)).1 = 1 / 2 ∧ m.lin (1, 0) = (1, 0))
    (h' : (m'.app (1 / 2, 1 / 2)).1 = 1 / 2 ∧ m'.lin (1, 0) = (1, 0)) (t : ℝ) :
    ((Block.slide m m' t).app (1 / 2, 1 / 2)).1 = 1 / 2 ∧
      (Block.slide m m' t).lin (1, 0) = (1, 0) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  have h2a := congrArg Prod.fst h2
  have h2b := congrArg Prod.snd h2
  have h4a := congrArg Prod.fst h4
  have h4b := congrArg Prod.snd h4
  simp only [Block.app_fst, Block.lin_fst, Block.lin_snd] at h1 h3 h2a h2b h4a h4b
  obtain ⟨S, hS⟩ : ∃ S, S = smoothStep (1 / 3) (2 / 3) t := ⟨_, rfl⟩
  refine ⟨?_, Prod.ext ?_ ?_⟩ <;>
    simp only [Block.slide, Block.app_fst, Block.lin_fst, Block.lin_snd, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← hS]
  · linear_combination (1 - S) * h1 + S * h3
  · linear_combination (1 - S) * h2a + S * h4a
  · linear_combination (1 - S) * h2b + S * h4b

/-- **A rebracketing has the class of vertical strands.** -/
theorem isClassOf_strands_struct {X Y : FreeMonoidalCategory (C × Bool)} {s : X ⟶ Y}
    {E : RibbonGraphB.Diagram (boundary X) (boundary Y)}
    (hE : E.figure = (RibbonDiagramB.struct s : RibbonDiagramB C X Y).figure) :
    E.graph.coupons = 0 ∧ ∃ (n c : ℕ) (S : FramedTangleB n c), E.IsTangle S ∧
      (TangleB.FramedHom.strands (boundary X).signs).IsClassOf S := by
  have h2 : E.figure.2 = ∅ := by
    rw [hE]
    simp only [figure, Boundary.tubeFigure_snd, Prod.snd_iSup, iSup_eq_iUnion, iUnion_empty]
  have h0 := (Diagram.coupons_eq_zero_iff_figure E).2 h2
  have key : ∀ z ∈ E.figure.1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1 := by
    intro z hz
    rw [hE] at hz
    simp only [figure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨⟨⟨m, m'⟩, a⟩, hmem, hz⟩ := hz
    obtain ⟨hm, -⟩ := List.of_mem_zip hmem
    obtain ⟨hm1, hm2⟩ := List.of_mem_zip hm
    obtain ⟨p, hp, t, -, x, hx, y, hy, w, rfl⟩ :=
      ((point a).mem_tubeFigure_fst (Block.contDiff_slide m m') z).1 hz
    obtain rfl : p = ((1 / 2, 1 / 2), (1, 0), a.1, a.2) := hp
    have hc := slide_centre (places_centre X m hm1) (places_centre Y m' hm2)
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ × ℝ × ℝ,
        γ = fun u => Block.tube (Block.slide m m') (1 / 2, 1 / 2, u) := ⟨_, rfl⟩
    have hγc : ContDiff ℝ ∞ γ := by
      have hs := Block.contDiff_slide m m'
      simp only [hγ, Block.tube, Block.app]
      have h : ContDiff ℝ ∞ fun u => (Block.slide m m' u).1 +
          (1 / 2 : ℝ) • (Block.slide m m' u).2.1 + (1 / 2 : ℝ) • (Block.slide m m' u).2.2 :=
        (hs.fst.add (hs.snd.fst.const_smul (1 / 2 : ℝ))).add (hs.snd.snd.const_smul (1 / 2 : ℝ))
      exact h.fst.prodMk (h.snd.prodMk contDiff_id)
    have hγd := (hγc.differentiable (by simp) t).hasDerivAt
    have hx1 : (deriv γ t).1 = 0 := by
      refine (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγd).unique ?_)
      refine (hasDerivAt_const t (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => ?_)
      simp only [hγ, Block.tube, Function.comp_apply, ContinuousLinearMap.coe_fst', (hc u).1]
    have hz1 : (deriv γ t).2.2 = 1 := by
      refine ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hγd).unique ?_)
      refine (hasDerivAt_id t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
      simp [hγ, Block.tube]
    have hderiv : deriv (fun u => Block.tube (Block.slide m m') (1 / 2, 1 / 2, u)) t = deriv γ t :=
      by rw [hγ]
    simp only [hderiv, (hc t).2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, smul_eq_mul, hz1, hx1]
    refine ⟨(hc t).1, mul_ne_zero (mul_ne_zero hx.ne' (outward_ne_zero _)) one_ne_zero, ?_⟩
    simpa using hy
  have hmono : E.IsMonotone := by
    intro r t ht
    have hz : (E.strand r t, (1 * outward (E.graph.dir r)) • deriv (E.strand r) t,
        (1 : ℝ) • E.framing r t + (0 : ℝ) • deriv (E.strand r) t, E.colouring.ribbon r) ∈
          E.figure.1 := ⟨r, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨h1, h3, h4⟩ := key _ hz
    simp only [one_mul, one_smul, zero_smul, add_zero, Prod.smul_snd, smul_eq_mul] at h1 h3 h4
    exact ⟨h1, h4, right_ne_zero_of_mul h3⟩
  exact ⟨h0, _, _, _, E.isTangle_tangleVia h0 (isCentred_boundary X) (isCentred_boundary Y) _ _,
    hmono.isClassOf_strands h0 (isCentred_boundary X) (isCentred_boundary Y) E.graph.arcEquiv
      E.graph.circleEquiv⟩

omit [RightRigidCategory C] [MonoidalCategory C] in
/-- The arc of a cup or cap over the centre, rotated, is an arch in the box of width `1`. -/
theorem toBox_arc_centre (top : Bool) (t : ℝ) :
    toBox (RibbonGraphB.arc top 0 (1 / 2, 1 / 2) t) =
      TangleB.Curve.bendArc (1 / 4) (1 / 2) top t := by
  have hS : RibbonGraphB.smoothStep (1 / 3) (2 / 3) t = TangleB.Curve.smoothStep t := by
    simp only [RibbonGraphB.smoothStep, TangleB.Curve.smoothStep]
    congr 1
    ring
  simp only [toBox, RibbonGraphB.arc, RibbonGraphB.arcHeight, TangleB.Curve.bendArc,
    TangleB.Curve.smoothHump, hS]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring
  · ring
  · cases top <;> simp [level, outward] <;> ring

/-- The framed arch of the box of width `1` has the oriented image and the framing of the rotated
figure of an arc over the centre. -/
theorem isTangle_rescale_arch {A B : Boundary C} {E : RibbonGraphB.Diagram A B} {top : Bool}
    {V : C} (hE : E.figure = Boundary.arcsFigure top 0 (point (V, true)))
    {T : FramedTangleB 1 0} (hw : T.width = 2) (hh : T.height = 1)
    (harc : T.arc = fun _ => TangleB.Curve.directed true (TangleB.Curve.bendArc (1 / 2) 1 top))
    (hframe : T.arcFrame = fun _ _ => (0, -1, 0)) :
    E.IsTangle (T.rescale (fun x => 1 / 2 * x) (fun z => z)
      (FramedTangleB.isIncrDiffeo_const_mul (by norm_num)) TangleB.isIncrDiffeo_id
      (mul_zero _) rfl) := by
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ × ℝ × ℝ, γ = RibbonGraphB.arc top 0 (1 / 2, 1 / 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ × ℝ × ℝ, β = TangleB.Curve.bendArc (1 / 2) 1 top := ⟨_, rfl⟩
  have hdir : TangleB.Curve.directed true β = β := funext fun t => by simp [TangleB.Curve.directed]
  have hpt : ∀ t, toBox (γ t) = (1 / 2 * (β t).1, (β t).2.1, (β t).2.2) := fun t => by
    rw [hγ, hβ, toBox_arc_centre]
    simp only [TangleB.Curve.bendArc]
    refine Prod.ext ?_ rfl
    ring
  have hγc : Differentiable ℝ γ := by
    have h1 : γ = fun t => ofBox (TangleB.Curve.bendArc (1 / 4) (1 / 2) top t) := funext fun t => by
      rw [hγ, ← toBox_arc_centre, ofBox_toBox]
    rw [h1]
    exact (contDiff_ofBox.comp (TangleB.Curve.bendArc_contDiff _ _ _)).differentiable (by simp)
  have hvel : ∀ t, toBoxL (deriv γ t) =
      (1 / 2 * (deriv β t).1, (deriv β t).2.1, (deriv β t).2.2) := fun t => by
    have hβd : HasDerivAt β (deriv β t) t := by
      rw [hβ]
      exact ((TangleB.Curve.bendArc_contDiff _ _ _).differentiable (by simp) t).hasDerivAt
    rw [← deriv_toBox_comp (hγc t), funext hpt]
    exact ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hβd).const_mul
      (1 / 2 : ℝ)).prodMk (((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
        hβd))).deriv
  have hfig : ∀ z, z ∈ E.figure.1 ↔ ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
      z = (γ s, (a * -1) • deriv γ s, b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e • deriv γ s, V) := by
    intro z
    have hv : ∀ s, arcFraming ((1 : ℝ), (0 : ℝ)) s = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := fun s => by
      simp [arcFraming]
    have ho : -outward true = (-1 : ℝ) := by simp [outward]
    simp only [hE, Boundary.arcsFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, exists_prop,
      point, mem_singleton_iff, exists_eq_left, arcFigure, mem_ofPred_eq, hv, ho, hγ]
  have hTarc : ∀ i, T.arc i = β := fun i => by
    rw [harc, ← hβ]
    exact hdir
  have hconv : ∀ (i : Fin 1) (t k : ℝ),
      Diagram.halveWidth (T.arc i t, k • deriv (T.arc i) t) =
        (toBox (γ t), -toBoxL ((k * -1) • deriv γ t)) := by
    intro i t k
    rw [hTarc i, map_smul, hvel, hpt, mul_neg_one, neg_smul, neg_neg]
    simp [Diagram.halveWidth, mul_left_comm k, Prod.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 1 / 2 * T.width = 1
    rw [hw]
    norm_num
  · exact hh
  · show (T.toTangleB.rescale (fun x => 1 / 2 * x) (fun z => z)
      (FramedTangleB.isIncrDiffeo_const_mul (by norm_num)) TangleB.isIncrDiffeo_id
      (mul_zero _) rfl).orientedCarrier = _
    rw [TangleB.orientedCarrier_rescale, Diagram.rescale_rule_eq_halveWidth]
    ext q
    constructor
    · rintro ⟨_, ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, -⟩, rfl⟩
      · exact ⟨_, (hfig _).2 ⟨t, ht, k, hk, 1, one_pos, 0, rfl⟩, (hconv i t k).symm⟩
      · exact j.elim0
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs, a, ha, b, -, e, rfl⟩ := (hfig z).1 hz
      exact ⟨_, Or.inl ⟨0, s, hs, a, ha, rfl⟩, hconv 0 s a⟩
  · intro q hq
    rw [FramedTangleB.framing_rescale, Diagram.rescale_rule_eq_halveWidth] at hq
    obtain ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, -⟩, rfl⟩ := hq
    · refine ⟨(γ t, (1 * -1) • deriv γ t, (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        (0 : ℝ) • deriv γ t, V), (hfig _).2 ⟨t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
      simp [Diagram.halveWidth, hTarc i, hframe, hpt]
    · exact j.elim0

/-- The framed cup, narrowed to width `1`, is a tangle of the drawing of a cup. -/
theorem isTangle_cup {V : C}
    {E : RibbonGraphB.Diagram (boundary FreeMonoidalCategory.unit)
      (boundary ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (V, false))))}
    (hE : E.figure = (RibbonDiagramB.cup V).figure) :
    ∃ S : FramedTangleB 1 0, E.IsTangle S ∧ (TangleB.FramedHom.cup true).IsClassOf S :=
  ⟨_, isTangle_rescale_arch hE rfl rfl rfl rfl,
    (TangleB.FramedHom.isClassOf_mk _ _).of_freeEndIsotopic
      (FramedTangleB.isotopic_rescale _ _ _ _ _).freeEndIsotopic⟩

/-- The framed cap, narrowed to width `1`, is a tangle of the drawing of a cap. -/
theorem isTangle_cap {V : C}
    {E : RibbonGraphB.Diagram
      (boundary ((FreeMonoidalCategory.of (V, false)).tensor (FreeMonoidalCategory.of (V, true))))
      (boundary FreeMonoidalCategory.unit)}
    (hE : E.figure = (RibbonDiagramB.cap V).figure) :
    ∃ S : FramedTangleB 1 0, E.IsTangle S ∧ (TangleB.FramedHom.cap true).IsClassOf S :=
  ⟨_, isTangle_rescale_arch hE rfl rfl rfl rfl,
    (TangleB.FramedHom.isClassOf_mk _ _).of_freeEndIsotopic
      (FramedTangleB.isotopic_rescale _ _ _ _ _).freeEndIsotopic⟩

end RibbonDiagramB

end
