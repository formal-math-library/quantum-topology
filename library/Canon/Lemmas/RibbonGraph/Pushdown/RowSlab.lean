/-
Cutting a diagram around a row of coupons that is drawn by an expression, after Cooke, Excision of
skein categories and factorisation homology, Definition 1.8.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.RowPicture
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Drawn
import Canon.Lemmas.RibbonGraph.Surface.Locality.Cut

/-!
# A drawn row in a diagram

Suppose that all coupons of a diagram stand in a window of heights that shows a row picture, and
that a part of this picture, stretched to the whole cube, is drawn by an expression. The diagram
is then cut below and above this part: the outer slabs have no coupons, so they are drawn up to
isomorphism, and the diagram is deformable to the drawing of a composite of three expressions.

* `RibbonGraphB.RowPicture.relevel_mem_figure`: moving a point of a row picture to a height with
  the same positions and slopes.
* `RibbonGraphB.Diagram.exists_isomorphic_drawn_of_cuts`: a diagram with a drawn slab and no
  coupons outside it is isomorphic to a drawing.
* `RibbonGraphB.Diagram.exists_isDeformableTo_drawn_of_rowWindow`: the statement above.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- A point of a ribbon in the plane lies at a height of its parameter set. -/
theorem height_mem_of_mem_planarFigure {I : Set ℝ} {f : ℝ → ℝ} {a : C × Bool}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (planarFigure I f a).1) :
    z.1.2.2 ∈ I := by
  obtain ⟨s, hs, x, -, y, -, w, rfl⟩ := hz
  exact hs

/-- A point of a ribbon in the plane, moved to a height of the same position and slope, is a
point of the ribbon. -/
theorem relevel_mem_planarFigure {I J : Set ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {a : C × Bool} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (planarFigure I f a).1) {c : ℝ} (hc : c ∈ J) (e : f c = f z.1.2.2)
    (e' : deriv f c = deriv f z.1.2.2) : relevel c 1 z ∈ (planarFigure J f a).1 := by
  have hγ : ∀ h, deriv (fun h => ((1 / 2 : ℝ), f h, h)) h = (0, deriv f h, 1) := fun h =>
    ((hasDerivAt_const h _).prodMk ((hf h).hasDerivAt.prodMk (hasDerivAt_id h))).deriv
  obtain ⟨s, hs, x, hx, y, hy, w, rfl⟩ := hz
  refine ⟨c, hc, x, hx, y, hy, w, ?_⟩
  simp only [hγ]
  simp [relevel, e, e']

/-- A point moved by a rescaling of the heights lies in the rescaled figure exactly when it lies
in the figure. -/
theorem Figure.relevel_mem_map_affine_iff (T : Figure C) (a : ℝ) {d : ℝ} (hd : d ≠ 0)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    relevel ((z.1.2.2 - a) / d) d⁻¹ z ∈ (T.map (heightMap fun x => (x - a) / d)).1 ↔
      z ∈ T.1 := by
  rw [Figure.map_heightMap_fst _ (by fun_prop)]
  have hdv : ∀ x, deriv (fun x => (x - a) / d) x = d⁻¹ := fun x => by simp [div_eq_mul_inv]
  simp only [hdv]
  refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
  rintro ⟨z', hz', e⟩
  have hh := congrArg (fun w => w.1.2.2) e
  simp only [relevel_height] at hh
  rw [div_left_inj' hd, sub_left_inj] at hh
  have := congrArg (relevel z.1.2.2 d) e
  rw [relevel_relevel, relevel_relevel, mul_inv_cancel₀ hd, relevel_self, ← hh,
    relevel_self] at this
  exact this ▸ hz'

variable [MonoidalCategory C] [RightRigidCategory C] {m : ℕ}

namespace RowPicture

variable {L : Fin m → CouponBlock C} (P : RowPicture L)

/-- A point of a row picture, moved to a height on the same side of the coupons at which all
positions and slopes are the same, is a point of the row picture. -/
theorem relevel_mem_figure (hd : ∀ s, Differentiable ℝ (P.position s)) {a bot top b a' b' : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (P.figure a bot top b).1)
    {c : ℝ} (hc : c ∈ Icc a' b') (hlow : z.1.2.2 ≤ bot → c ≤ bot)
    (hhigh : top ≤ z.1.2.2 → top ≤ c)
    (he : ∀ s, P.position s c = P.position s z.1.2.2 ∧
      deriv (P.position s) c = deriv (P.position s) z.1.2.2) :
    relevel c 1 z ∈ (P.figure a' bot top b').1 := by
  rcases hz with ⟨k, i, hz⟩ | ⟨k, i, hz⟩ | ⟨k, i, hz⟩
  · exact Or.inl ⟨k, i, relevel_mem_planarFigure (hd (.through k i)) hz hc
      (he (.through k i)).1 (he (.through k i)).2⟩
  · exact Or.inr <| Or.inl ⟨k, i, relevel_mem_planarFigure (hd (.below k i)) hz
      ⟨hc.1, hlow (height_mem_of_mem_planarFigure hz).2⟩
      (he (.below k i)).1 (he (.below k i)).2⟩
  · exact Or.inr <| Or.inr ⟨k, i, relevel_mem_planarFigure (hd (.above k i)) hz
      ⟨hhigh (height_mem_of_mem_planarFigure hz).1, hc.2⟩
      (he (.above k i)).1 (he (.above k i)).2⟩

/-- The row picture over a smaller interval of heights is the part of the row picture there. -/
theorem mem_figure_iff_of_subset (hd : ∀ s, Differentiable ℝ (P.position s))
    {a bot top b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (hbot : bot ≤ b') (htop : a' ≤ top)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (P.figure a' bot top b').1 ↔ z ∈ (P.figure a bot top b).1 ∧ z.1.2.2 ∈ Icc a' b' := by
  constructor
  · intro hz
    have hh : z.1.2.2 ∈ Icc a' b' := by
      rcases hz with ⟨k, i, hz⟩ | ⟨k, i, hz⟩ | ⟨k, i, hz⟩ <;>
        have := height_mem_of_mem_planarFigure hz <;> constructor <;> linarith [this.1, this.2]
    refine ⟨?_, hh⟩
    rw [← relevel_self z]
    exact P.relevel_mem_figure hd hz ⟨ha.trans hh.1, hh.2.trans hb⟩ id id fun s => ⟨rfl, rfl⟩
  · rintro ⟨hz, hh⟩
    rw [← relevel_self z]
    exact P.relevel_mem_figure hd hz hh id id fun s => ⟨rfl, rfl⟩

end RowPicture

namespace Diagram

variable {A B : Boundary C}

/-- A height near which a diagram is the vertical ribbons over a boundary, and away from which
its coupons stay, is a cut with that boundary as section. -/
theorem isCut_of_column (T : Diagram A B) (Z : Boundary C) {t η : ℝ} (hη : 0 < η) (h0 : η ≤ t)
    (h1 : t + η ≤ 1)
    (h : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, |z.1.2.2 - t| ≤ η →
      (z ∈ T.figure.1 ↔ z ∈ Z.column))
    (hc : ∀ w ∈ T.figure.2, ∀ q, η < |(w.1 q).2.2 - t|) :
    T.toSurface.IsCut t ∧ Z.toSurface.IsSection T.toSurface.figure t := by
  have hinj : Function.Injective fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      ((((z.1.1, z.1.2.1), z.1.2.2), z.2) : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
    fun z z' e => Prod.ext (surfacePt_injective (congrArg Prod.fst e)) (congrArg Prod.snd e :)
  have hcol : ∀ z : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, |z.1.2 - t| ≤ η →
      (z ∈ T.toSurface.figure.1 ↔ z ∈ (Z.toSurface.segments (Icc 0 1)).1) := by
    intro z hz
    obtain ⟨z₀, rfl⟩ : ∃ z₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
        ((((z₀.1.1, z₀.1.2.1), z₀.1.2.2), z₀.2) : _) = z :=
      ⟨((z.1.1.1, z.1.1.2, z.1.2), z.2), rfl⟩
    rw [← SurfaceBoundary.cylinder_eq_segments, Z.cylinder_toSurface, T.figure_toSurface]
    simp only [Figure.toSurface]
    rw [hinj.mem_set_image, hinj.mem_set_image, h z₀ hz, Z.mem_cylinder_iff]
    refine (and_iff_right ?_).symm
    obtain ⟨ha, hb⟩ := abs_le.1 hz
    constructor <;> linarith
  refine ⟨⟨Z.toSurface, η, hη, hcol, fun w hw q => ?_⟩, ?_⟩
  · rw [T.figure_toSurface] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    exact hc w₀ hw₀ q
  · ext z
    rw [mem_ofPred_eq, SurfaceBoundary.mem_segments_iff _
      (singleton_subset_iff.2 (show t ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)),
      mem_singleton_iff]
    refine and_congr_left fun hz => hcol z ?_
    rw [hz, sub_self, abs_zero]
    exact hη.le

/-- Between two heights on one side of the coupons between which all positions are constant, a
window of a diagram is the same at all heights. -/
theorem relevel_mem_figure_iff_of_rowWindow {T : Diagram A B} {L : Fin m → CouponBlock C}
    {P : RowPicture L} {lo bot top hi : ℝ} (hd : ∀ s, Differentiable ℝ (P.position s))
    (hbt : bot < top) (hw : T.IsRowWindow P lo bot top hi) {a b : ℝ} (hab : a < b) (ha : lo ≤ a)
    (hb : b ≤ hi) (hside : b ≤ bot ∨ top ≤ a)
    (hconst : ∀ s, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, P.position s x = P.position s y)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1.2.2 ∈ Icc a b) {c : ℝ}
    (hc : c ∈ Icc a b) : z ∈ T.figure.1 ↔ relevel c 1 z ∈ T.figure.1 := by
  have hder : ∀ s, ∀ x ∈ Icc a b, deriv (P.position s) x = 0 := fun s x hx =>
    (uniqueDiffOn_Icc hab x hx).eq_deriv _ (hd s x).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const x (Icc a b) (P.position s x)).congr
        (fun y hy => hconst s y hy x hx) rfl)
  have key : ∀ (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) (c : ℝ), z.1.2.2 ∈ Icc a b →
      c ∈ Icc a b → z ∈ T.figure.1 → relevel c 1 z ∈ T.figure.1 := by
    intro z c hz hc hT
    refine ((hw.1 _).2 (P.relevel_mem_figure hd
      ((hw.1 z).1 ⟨hT, ha.trans hz.1, hz.2.trans hb⟩) ⟨ha.trans hc.1, hc.2.trans hb⟩
      (fun h => ?_) (fun h => ?_) fun s => ⟨hconst s c hc _ hz, ?_⟩)).1
    · rcases hside with h' | h' <;> linarith [hz.1, hc.2]
    · rcases hside with h' | h' <;> linarith [hz.2, hc.1]
    · rw [hder s c hc, hder s _ hz]
  refine ⟨key z c hz hc, fun h => ?_⟩
  have := key (relevel c 1 z) z.1.2.2 hc hz h
  rwa [relevel_relevel, one_mul, relevel_self] at this

/-- A diagram that has no coupons outside the slab between two cuts, and in this slab the figure
of a drawing, is isomorphic to a drawing. -/
theorem exists_isomorphic_drawn_of_cuts {X Y Z₁ Z₂ : FreeMonoidalCategory (C × Bool)}
    (T : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hcut₁ : T.toSurface.IsCut a)
    (hcut₂ : T.toSurface.IsCut b)
    (hsec₁ : (RibbonDiagramB.boundary Z₁).toSurface.IsSection T.toSurface.figure a)
    (hsec₂ : (RibbonDiagramB.boundary Z₂).toSurface.IsSection T.toSurface.figure b)
    (hheight : ∀ w ∈ T.figure.2, ∀ q, (w.1 q).2.2 ∈ Ioo a b) (D : RibbonDiagramB C Z₁ Z₂)
    (E : Diagram (RibbonDiagramB.boundary Z₁) (RibbonDiagramB.boundary Z₂))
    (hE : E.figure = RibbonDiagramB.figure D)
    (hmid : E.toSurface.figure = T.toSurface.figure.slabPart a b) :
    ∃ (D' : RibbonDiagramB C X Y)
      (E' : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
      E'.figure = RibbonDiagramB.figure D' ∧ T.Isomorphic E' := by
  set S := T.toSurface with hS
  have hW : ∀ x ∈ S.support, x.1 ∈ openSquareOpens := fun x hx => S.fst_mem_of_mem_support hx
  obtain ⟨T₀, hT₀⟩ := S.exists_figure_eq_slabPart (a := 0)
    (by simpa [level] using S.isCut_level false) hcut₁ le_rfl (by linarith) (by linarith)
    (fun x hx _ => hW x hx)
    (show (RibbonDiagramB.boundary X).toSurface.IsSection S.figure 0 by
      simpa [level] using S.isSection_level false) hsec₁
  obtain ⟨T₂, hT₂⟩ := S.exists_figure_eq_slabPart (b := 1) hcut₂
    (by simpa [level] using S.isCut_level true) (by linarith) (by linarith) le_rfl
    (fun x hx _ => hW x hx) hsec₂
    (show (RibbonDiagramB.boundary Y).toSurface.IsSection S.figure 1 by
      simpa [level] using S.isSection_level true)
  obtain ⟨T₁₂, hT₁₂⟩ := S.exists_figure_eq_slabPart (b := 1) hcut₁
    (by simpa [level] using S.isCut_level true) (by linarith) (by linarith) le_rfl
    (fun x hx _ => hW x hx) hsec₁
    (show (RibbonDiagramB.boundary Y).toSurface.IsSection S.figure 1 by
      simpa [level] using S.isSection_level true)
  obtain ⟨F₁₂, hF₁₂, hiso₁₂⟩ := SurfaceDiagram.exists_isStack_of_slabPart (S := S)
    (show a < b by linarith) (show b < 1 by linarith) hmid hT₂ hT₁₂
  obtain ⟨F, hF, hiso⟩ := SurfaceDiagram.exists_isStack_of_slabPart (S := S) (T := S)
    (show 0 < a by linarith) (show a < 1 by linarith) hT₀ hT₁₂ S.slabPart_figure.symm
  have hF' : T₀.ofSurface.IsStack T₁₂.ofSurface F.ofSurface :=
    (Diagram.isStack_toSurface_iff _ _ _).1 hF
  have hF₁₂' : E.IsStack T₂.ofSurface F₁₂.ofSurface :=
    (Diagram.isStack_toSurface_iff _ _ _).1 hF₁₂
  have hi : T.Isomorphic F.ofSurface := Diagram.isomorphic_of_toSurface hiso.isomorphic
  have hi₁₂ : T₁₂.ofSurface.Isomorphic F₁₂.ofSurface :=
    Diagram.isomorphic_of_toSurface hiso₁₂.isomorphic
  -- the outer slabs have no coupons
  have hnone : ∀ {a' b' : ℝ} {A' B' : Boundary C}
      (T' : SurfaceDiagram openSquareOpens A'.toSurface B'.toSurface),
      T'.figure = S.figure.slabPart a' b' → (b' ≤ a ∨ b ≤ a') →
      T'.ofSurface.graph.coupons = 0 := by
    intro a' b' A' B' T' h hout
    rw [coupons_eq_zero_iff_figure, eq_empty_iff_forall_notMem]
    intro w hw'
    have : ((fun q => surfacePt (w.1 q)), w.2) ∈ T'.ofSurface.toSurface.figure.2 := by
      rw [T'.ofSurface.figure_toSurface]
      exact ⟨w, hw', rfl⟩
    rw [show T'.ofSurface.toSurface = T' from Diagram.surfaceEquiv.right_inv T', h] at this
    obtain ⟨w₁, ⟨hw₁, p, ⟨q, rfl⟩, -, hp⟩, -⟩ := this
    rw [hS, T.figure_toSurface] at hw₁
    obtain ⟨w₀, hw₀, rfl⟩ := hw₁
    obtain ⟨h1, h2⟩ := hheight w₀ hw₀ q
    rcases hout with h' | h'
    · exact (hp.2.trans h').not_gt h1
    · exact (h'.trans hp.1).not_gt h2
  obtain ⟨D₀, -, E₀, hE₀, hi₀⟩ :=
    T₀.ofSurface.exists_isomorphic_drawn (hnone T₀ hT₀ (Or.inl le_rfl))
  obtain ⟨D₂, -, E₂, hE₂, hi₂⟩ :=
    T₂.ofSurface.exists_isomorphic_drawn (hnone T₂ hT₂ (Or.inr le_rfl))
  -- stack the drawings
  obtain ⟨G₁₂, hG₁₂⟩ := E.exists_isStack E₂
  obtain ⟨G', hG'⟩ := E₀.exists_isStack T₁₂.ofSurface
  obtain ⟨G, hG⟩ := E₀.exists_isStack G₁₂
  have hiG : T.Isomorphic G := Relation.EqvGen.trans _ _ _ hi <|
    Relation.EqvGen.trans _ _ _ (hi₀.stack_left hF' hG') <|
      Isomorphic.stack_right (Relation.EqvGen.trans _ _ _ hi₁₂ (hi₂.stack_right hF₁₂' hG₁₂))
        hG' hG
  refine ⟨D₀.comp (D.comp D₂), G, ?_, hiG⟩
  have eG : G.figure = E₀.figure.map (squeeze false) ⊔ G₁₂.figure.map (squeeze true) :=
    Prod.ext hG.1 hG.2
  have eG₁₂ : G₁₂.figure = E.figure.map (squeeze false) ⊔ E₂.figure.map (squeeze true) :=
    Prod.ext hG₁₂.1 hG₁₂.2
  rw [eG, eG₁₂, hE₀, hE₂, hE]
  rfl

/-- **A drawn row in a window.** A diagram that shows a drawn row in a window and nothing but
ribbons elsewhere is deformable to a drawing. -/
theorem exists_isDeformableTo_drawn_of_rowWindow
    {X Y Z₁ Z₂ : FreeMonoidalCategory (C × Bool)}
    (T : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    {L : Fin m → CouponBlock C} {P : RowPicture L} {lo bot top hi : ℝ} (hlo : 0 < lo)
    (hhi : hi < 1) (hlo' : lo < 2 * bot - top) (hhi' : 2 * top - bot < hi)
    (hP : P.IsOrdered lo bot top hi) (hw : T.IsRowWindow P lo bot top hi)
    (hbot : ∀ s x, x ≤ 2 * bot - top → ∀ y, y ≤ 2 * bot - top → P.position s x = P.position s y)
    (htop : ∀ s x, 2 * top - bot ≤ x → ∀ y, 2 * top - bot ≤ y → P.position s x = P.position s y)
    (D : RibbonDiagramB C Z₁ Z₂)
    (hD : RibbonDiagramB.figure D = (P.figure (2 * bot - top) bot top (2 * top - bot)).map
      (heightMap fun x => (x - (2 * bot - top)) / (3 * (top - bot)))) :
    ∃ (D' : RibbonDiagramB C X Y)
      (E : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
      E.figure = RibbonDiagramB.figure D' ∧ T.IsDeformableTo E := by
  have hbt := hP.bot_lt
  have hd : ∀ s, Differentiable ℝ (P.position s) := fun s =>
    (hP.contDiff s).differentiable (by simp)
  set c₁ := 2 * bot - top with hc₁
  set c₂ := 2 * top - bot with hc₂
  have hL : 0 < 3 * (top - bot) := by linarith
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn D
  obtain ⟨δ, hδ⟩ := E.exists_isCollar
  -- the middle slab is the drawing
  have hsub : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      z ∈ (P.figure c₁ bot top c₂).1 ↔ z ∈ T.figure.1 ∧ z.1.2.2 ∈ Icc c₁ c₂ := by
    intro z
    rw [P.mem_figure_iff_of_subset hd hlo'.le hhi'.le (by linarith) (by linarith), ← hw.1]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, hlo'.le.trans h.2.1, h.2.2.trans hhi'.le⟩, h.2⟩⟩
  have hmid : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1.2.2 ∈ Icc c₁ c₂ →
      (z ∈ T.figure.1 ↔
        relevel ((z.1.2.2 - c₁) / (3 * (top - bot))) (3 * (top - bot))⁻¹ z ∈ E.figure.1) := by
    intro z hz
    rw [hE, hD, Figure.relevel_mem_map_affine_iff _ c₁ hL.ne', hsub z, and_iff_left hz]
  -- near the cuts the diagram is vertical
  obtain ⟨η, hη, hη₁, hη₂, hη₃, hη₄⟩ : ∃ η > 0, η ≤ c₁ - lo ∧ η ≤ hi - c₂ ∧
      η ≤ δ * (3 * (top - bot)) ∧ η < top - bot := by
    have hpos : 0 < min (min (c₁ - lo) (hi - c₂))
        (min (δ * (3 * (top - bot))) (top - bot)) :=
      lt_min (lt_min (sub_pos.2 hlo') (sub_pos.2 hhi'))
        (lt_min (mul_pos hδ.pos hL) (sub_pos.2 hbt))
    exact ⟨_, half_pos hpos,
      (half_le_self hpos.le).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (half_le_self hpos.le).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (half_le_self hpos.le).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (half_lt_self hpos).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsmall : δ * (3 * (top - bot)) < 3 * (top - bot) := by nlinarith [hδ.lt]
  have hnear₁ : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, |z.1.2.2 - c₁| ≤ η →
      (z ∈ T.figure.1 ↔ z ∈ (RibbonDiagramB.boundary Z₁).column) := by
    intro z hz
    obtain ⟨ha, hb⟩ := abs_le.1 hz
    have key : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
        z.1.2.2 ∈ Icc c₁ (c₁ + η) →
        (z ∈ T.figure.1 ↔ z ∈ (RibbonDiagramB.boundary Z₁).column) := by
      intro z hz
      rw [hmid z ⟨hz.1, by linarith [hz.2]⟩, hδ.bot z ?_ (inv_pos.2 hL)]
      · exact and_iff_right (div_nonneg (sub_nonneg.2 hz.1) hL.le)
      · rw [div_le_iff₀ hL]
        linarith [hz.2]
    rcases le_or_gt c₁ z.1.2.2 with h | h
    · exact key z ⟨h, by linarith⟩
    rw [← (RibbonDiagramB.boundary Z₁).relevel_mem_column (s := c₁) one_pos z,
      ← key _ ⟨le_rfl, le_add_of_nonneg_right hη.le⟩]
    exact relevel_mem_figure_iff_of_rowWindow hd hbt hw hlo' le_rfl (by linarith)
      (Or.inl (by linarith)) (fun s x hx y hy => hbot s x hx.2 y hy.2) ⟨by linarith, h.le⟩
      ⟨hlo'.le, le_rfl⟩
  have hnear₂ : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, |z.1.2.2 - c₂| ≤ η →
      (z ∈ T.figure.1 ↔ z ∈ (RibbonDiagramB.boundary Z₂).column) := by
    intro z hz
    obtain ⟨ha, hb⟩ := abs_le.1 hz
    have key : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
        z.1.2.2 ∈ Icc (c₂ - η) c₂ →
        (z ∈ T.figure.1 ↔ z ∈ (RibbonDiagramB.boundary Z₂).column) := by
      intro z hz
      rw [hmid z ⟨by linarith [hz.1], hz.2⟩, hδ.top z ?_ (inv_pos.2 hL)]
      · refine and_iff_right ?_
        rw [div_le_one hL]
        linarith [hz.2]
      · rw [le_div_iff₀ hL]
        linarith [hz.1]
    rcases le_or_gt z.1.2.2 c₂ with h | h
    · exact key z ⟨by linarith, h⟩
    rw [← (RibbonDiagramB.boundary Z₂).relevel_mem_column (s := c₂) one_pos z,
      ← key _ ⟨sub_le_self _ hη.le, le_rfl⟩]
    exact relevel_mem_figure_iff_of_rowWindow hd hbt hw hhi' (by linarith) le_rfl
      (Or.inr (by linarith)) (fun s x hx y hy => htop s x hx.1 y hy.1) ⟨h.le, by linarith⟩
      ⟨le_rfl, hhi'.le⟩
  have hheight : ∀ w ∈ T.figure.2, ∀ q, (w.1 q).2.2 ∈ Icc bot top := by
    intro w hwT q
    rw [hw.2] at hwT
    obtain ⟨k, rfl⟩ := hwT
    have hq : q.1.2 ∈ Icc (0 : ℝ) 1 := q.2.2
    show bot + (top - bot) * q.1.2 ∈ Icc bot top
    constructor <;> nlinarith [hq.1, hq.2]
  obtain ⟨hcut₁, hsec₁⟩ := T.isCut_of_column _ hη (t := c₁) (by linarith) (by linarith) hnear₁
    fun w hw' q => lt_of_lt_of_le (by linarith [(hheight w hw' q).1]) (le_abs_self _)
  obtain ⟨hcut₂, hsec₂⟩ := T.isCut_of_column _ hη (t := c₂) (by linarith) (by linarith) hnear₂
    fun w hw' q => lt_of_lt_of_le (by linarith [(hheight w hw' q).2]) (neg_le_abs _)
  have hmidfig : E.toSurface.figure = T.toSurface.figure.slabPart c₁ c₂ := by
    have hin : T.toSurface.figure.inside ((univ : Set (ℝ × ℝ)) ×ˢ Icc c₁ c₂) =
        (P.figure c₁ bot top c₂).toSurface := by
      rw [T.figure_toSurface]
      refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
      · constructor
        · rintro ⟨⟨z₀, hz₀, rfl⟩, -, hh⟩
          exact ⟨z₀, (hsub z₀).2 ⟨hz₀, hh⟩, rfl⟩
        · rintro ⟨z₀, hz₀, rfl⟩
          exact ⟨⟨z₀, ((hsub z₀).1 hz₀).1, rfl⟩, mem_univ _, ((hsub z₀).1 hz₀).2⟩
      · constructor
        · rintro ⟨⟨w₀, hw₀, rfl⟩, -⟩
          exact ⟨w₀, hw.2 ▸ hw₀, rfl⟩
        · rintro ⟨w₀, hw₀, rfl⟩
          have hw' : w₀ ∈ T.figure.2 := by rw [hw.2]; exact hw₀
          refine ⟨⟨w₀, hw', rfl⟩, _, ⟨⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one,
            left_mem_Icc.2 zero_le_one⟩⟩, rfl⟩, mem_univ _, ?_⟩
          obtain ⟨h1, h2⟩ := hheight w₀ hw' ⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one,
            left_mem_Icc.2 zero_le_one⟩⟩
          exact ⟨le_trans (by linarith) h1, h2.trans (by linarith)⟩
    rw [SurfaceFigure.slabPart, hin, E.figure_toSurface, hE, hD,
      Figure.toSurface_map fun z _ =>
        ((contDiff_heightMap (by fun_prop)).differentiable (by simp)).differentiableAt]
    congr 1
    funext q
    simp only [slabMap, heightMap, surfacePt, spacePt]
    rw [show c₂ - c₁ = 3 * (top - bot) by rw [hc₁, hc₂]; ring]
  obtain ⟨D', E', hE', hiso⟩ := T.exists_isomorphic_drawn_of_cuts (by linarith) (by linarith)
    (by linarith) hcut₁ hcut₂ hsec₁ hsec₂
    (fun w hwT q => ⟨lt_of_lt_of_le (by linarith) (hheight w hwT q).1,
      (hheight w hwT q).2.trans_lt (by linarith)⟩) D E hE hmidfig
  exact ⟨D', E', hE', hiso.isDeformableTo (RibbonDiagramB.isCentred_boundary X)
    (RibbonDiagramB.isCentred_boundary Y)⟩

end Diagram

end RibbonGraphB

end
