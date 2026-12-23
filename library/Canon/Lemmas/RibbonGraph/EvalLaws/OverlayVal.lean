/-
The value of a diagram that is two diagrams laid over one another.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CouponCopy
import Canon.Lemmas.RibbonGraph.EvalLaws.Overlay
import Canon.Lemmas.RibbonGraph.EvalLaws.OverlayCut
import Canon.Lemmas.RibbonGraph.Tail.CutSide
import Canon.Lemmas.RibbonGraph.EvalLaws.InPlace
import Canon.Lemmas.RibbonGraph.EvalLaws.StackPlug
import Canon.Lemmas.RibbonGraph.EvalLaws.SpliceLow
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingExists
import Canon.Lemmas.RibbonGraph.Tail.CutUpright
import Canon.Lemmas.RibbonGraph.EvalLaws.UprightTails

/-!
# The value of an overlay of two diagrams

Let `H` be a ribbon diagram that below the middle height of the cube is a diagram `P` and above
it a diagram `Q`, where `P` consists of vertical ribbons near and above the middle height and `Q`
of vertical ribbons near and below it, and let the coupons of `H` be the coupons of `P` and the
coupons of `Q`. If `Q` has cuttings whose tails come down vertically, to the right of any given
line, from a height above the middle, then for suitable cuttings of the three diagrams the value
of the cutting of `H` is the value of the cutting of `P` followed by the value of the cutting of
`Q` (`RibbonGraphB.Diagram.exists_cutting_val_eq_comp_of_overlay`).

The cutting of `H` is made of a cutting of `P` and of a cutting of `Q` to the right of it
(`RibbonGraphB.Diagram.TailSystem.copyUnion`). Its cut diagram is, below the middle height, the
cut diagram of `P` with the vertical ribbons over the feet of `Q` on its right
(`RibbonGraphB.Diagram.exists_union_cylinder`), and above it the cut diagram of `Q`; the plugs of
the coupons of `H` are those of `P` and of `Q` (`RibbonGraphB.Diagram.plugVal_stack`).
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B E : Boundary V}

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of cut diagrams with plugs, for a stack.** Let the coupons of a diagram `H` be
those of two diagrams `F` and `G`, with the same words of feet and the same plugs, and let `EF`,
`EG`, `EH` be cut diagrams for lists `σF`, `σG` of the coupons of `F` and `G` and for the list of
`H` made of them. If the value of `EH` is the value of a diagram `P` followed by the value of
`EG`, where the value of `P` is the value of `EF` with the identity of the word of a boundary `W`
on its right, then the value of `EH` with the plugs of `H` is the value of `EF` with the plugs
of `F` followed by the value of `EG` with the plugs of `G`. -/
theorem plugVal_stack {F : Diagram A B} {G : Diagram B E} {H : Diagram A E}
    (κF : Fin F.graph.coupons → Fin H.graph.coupons)
    (κG : Fin G.graph.coupons → Fin H.graph.coupons)
    (hwF : ∀ c, H.footWord (κF c) = F.footWord c) (hwG : ∀ c, H.footWord (κG c) = G.footWord c)
    (pF : ∀ c, 𝟙_ V ⟶ listObj signedObj (F.footWord c))
    (pG : ∀ c, 𝟙_ V ⟶ listObj signedObj (G.footWord c))
    (pH : ∀ c, 𝟙_ V ⟶ listObj signedObj (H.footWord c))
    (hpF : ∀ c, pH (κF c) = pF c ≫ (castIso signedObj (hwF c).symm).hom)
    (hpG : ∀ c, pH (κG c) = pG c ≫ (castIso signedObj (hwG c).symm).hom)
    (σF : List (Fin F.graph.coupons)) (σG : List (Fin G.graph.coupons))
    {AF AH M W : Boundary V}
    (hAF : AF.colWord = A.colWord ++ F.footWords σF)
    (hM : M.colWord = B.colWord ++ G.footWords σG)
    (hAH : AH.colWord = A.colWord ++ H.footWords (σF.map κF ++ σG.map κG))
    (hwA : AH.colWord = AF.colWord ++ W.colWord) (hwB : M.colWord = B.colWord ++ W.colWord)
    {EF : Diagram AF B} {EG : Diagram M E} {EH : Diagram AH E} {P : Diagram AH M}
    (hF0 : EF.graph.coupons = 0) (hG0 : EG.graph.coupons = 0) (hH0 : EH.graph.coupons = 0)
    (hP0 : P.graph.coupons = 0) (hcAF : AF.IsCentred) (hcAH : AH.IsCentred)
    (hcM : M.IsCentred) (hcB : B.IsCentred) (hcE : E.IsCentred)
    (hE : EH.freeVal hθ hH0 hcAH hcE = P.freeVal hθ hP0 hcAH hcM ≫ EG.freeVal hθ hG0 hcM hcE)
    (hP : (P.tangleClass hP0 hcAH hcM).cval hθ AH.colWord M.colWord =
      (castIso signedObj hwA).hom ≫ (appIso signedObj AF.colWord W.colWord).hom ≫
        (EF.tangleClass hF0 hcAF hcB).cval hθ AF.colWord B.colWord ▷
          listObj signedObj W.colWord ≫
        (appIso signedObj B.colWord W.colWord).inv ≫ (castIso signedObj hwB).inv) :
    H.plugVal hθ pH (σF.map κF ++ σG.map κG) EH hH0 hcAH hcE hAH =
      F.plugVal hθ pF σF EF hF0 hcAF hcB hAF ≫ G.plugVal hθ pG σG EG hG0 hcM hcE hM := by
  have h := plugInsert_stack κF κG hwF hwG pF pG pH hpF hpG σF σG hAF hM hAH hwA hwB
    ((EF.tangleClass hF0 hcAF hcB).cval hθ AF.colWord B.colWord)
  rw [plugVal, plugVal, plugVal, hE, freeVal, hP, freeVal, freeVal]
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% h]


/-! ### Tails below and above a height -/

section Tails

variable {D : Diagram A B}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A point of a ribbon of a diagram is the position of a point of its figure. -/
theorem exists_mem_figure_fst_eq (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ z ∈ D.figure.1, z.1 = D.strand r s := by
  have : D.strand r s ∈ (fun z => z.1) '' D.figure.1 := by
    rw [image_fst_figure]
    exact mem_iUnion.2 ⟨r, s, hs, rfl⟩
  exact this

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The position of a point of the figure of a diagram is a point of a ribbon. -/
theorem exists_strand_of_mem_figure (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ D.figure.1) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = D.strand r s := by
  have : z.1 ∈ (fun z => z.1) '' D.figure.1 := ⟨z, hz, rfl⟩
  rw [image_fst_figure] at this
  obtain ⟨r, s, hs, h⟩ := mem_iUnion.1 this
  exact ⟨r, s, hs, h.symm⟩

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A descending tail of a coupon that lies below a height lies below that height. -/
theorem Tail.height_lt_of_mem_region {c : Fin D.graph.coupons} {T : D.Tail c}
    (hm : T.IsMonotone) {h : ℝ} (hsq : ∀ q ∈ unitSquare, (D.plaque c q).2.2 < h) {q : ℝ × ℝ}
    (hq : q ∈ T.region) : (T.chart q).2.2 < h := by
  rcases hq with hq | hq
  · rw [T.chart_eq q (by linarith [T.margin_pos, hq.2.1])]
    exact hsq q hq
  · obtain ⟨x, y⟩ := q
    have h0 : (x, (0 : ℝ)) ∈ unitSquare :=
      ⟨⟨by linarith [T.column_pos, hq.1.1], by linarith [T.column_lt, hq.1.2]⟩,
        ⟨le_rfl, zero_le_one⟩⟩
    have h1 := hm.height_le hq.1 hq.2.1 hq.2.2 le_rfl
    rw [T.chart_eq (x, 0) (by simpa using T.margin_pos)] at h1
    exact h1.trans_lt (hsq _ h0)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The feet of a separated system of tails are the points of a centred boundary. -/
theorem TailSystem.exists_boundary_pts_eq_feet {τ : D.TailSystem} (hτ : τ.IsSeparated) :
    ∃ W : Boundary V, W.pts = τ.feet ∧ W.IsCentred :=
  ⟨{ pts := τ.feet
     finite := Set.finite_range _
     mem_openSquare := fun a ha => (τ.bottom hτ).mem_openSquare a (Or.inr ha)
     framing_ne_zero := fun a ha => (τ.bottom hτ).framing_ne_zero a (Or.inr ha)
     position_injective := fun a ha b hb h =>
       (τ.bottom hτ).position_injective a (Or.inr ha) b (Or.inr hb) h }, rfl, by
    rintro a ⟨ℓ, rfl⟩
    exact ⟨rfl, rfl⟩⟩

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- Up to a height up to which the tails of a system stand upright, and which lies below the
coupons and the first pieces of the spliced curves, the spliced continuations of the legs are
the vertical ribbons over the feet. -/
theorem TailSystem.mem_iUnion_spliceFigure_iff_mem_cylinder {τ : D.TailSystem} {δ η : ℝ}
    (hf : τ.IsFine δ η) (hm : ∀ c, (τ c).IsMonotone) {h : ℝ} (h1 : h ≤ 1)
    (hup : τ.IsUpright h) (hsq : ∀ c, ∀ q ∈ unitSquare, h < (D.plaque c q).2.2)
    (hsp : ∀ ℓ, ∀ t ∈ Ioc 0 (2 * δ), h < (τ.splice δ ℓ t).2.2) {W : Boundary V}
    (hW : W.pts = τ.feet) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V}
    (hz : z.1.2.2 ≤ h) : z ∈ ⋃ ℓ, τ.spliceFigure δ ℓ ↔ z ∈ W.cylinder.1 := by
  have key : ∀ ℓ : D.graph.Leg, z ∈ τ.spliceFigure δ ℓ ↔ 0 ≤ z.1.2.2 ∧ ∃ x > (0 : ℝ),
      ∃ y > (0 : ℝ), z.1.1 = (τ.foot ℓ).1.1 ∧ z.1.2.1 = (τ.foot ℓ).1.2 ∧ z.2.1.1 = 0 ∧
      z.2.1.2.1 = 0 ∧ z.2.1.2.2 = x * outward (τ.foot ℓ).2.2.2 ∧
      z.2.2.1.1 = y * (τ.foot ℓ).2.1.1 ∧ z.2.2.1.2.1 = y * (τ.foot ℓ).2.1.2 ∧
      z.2.2.2 = (τ.foot ℓ).2.2.1 := by
    intro ℓ
    obtain ⟨y₁, hy₁, hv, hrow⟩ := hup ℓ.coupon
    have hcol := τ.legColumn_mem ℓ
    exact TailSystem.mem_spliceFigure_iff_of_height_le hf ℓ (hm _) hy₁ hv
      (hrow _ ⟨hcol.1.le, hcol.2.le⟩) (hsq _) (hsp ℓ) hz
  rw [W.mem_cylinder_iff]
  constructor
  · intro hmem
    obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 hmem
    obtain ⟨h0, hrest⟩ := (key ℓ).1 hℓ
    exact ⟨⟨h0, hz.trans h1⟩, τ.foot ℓ, hW ▸ ⟨ℓ, rfl⟩, hrest⟩
  · rintro ⟨hI, a, ha, hrest⟩
    rw [hW] at ha
    obtain ⟨ℓ, rfl⟩ := ha
    exact mem_iUnion.2 ⟨ℓ, (key ℓ).2 ⟨hI.1, hrest⟩⟩

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram cut along a separated system of tails with a splicing width below a bound under
which all widths are fine is the diagram cut along the tails. -/
theorem TailSystem.isCut_cutDiagram {τ : D.TailSystem} (hτ : τ.IsSeparated) {η δ₀ : ℝ}
    (hfine : ∀ δ ∈ Ioo 0 δ₀, τ.IsFine δ η) {δ : ℝ} (hδ : δ ∈ Ioo 0 δ₀) (A' : Boundary V)
    (hA' : A'.pts = A.pts ∪ τ.feet) : τ.IsCut (τ.cutDiagram hτ (hfine δ hδ) A' hA') :=
  ⟨hA', δ₀, fun δ' hδ' => ⟨τ.cutDiagram hτ (hfine δ' hδ') A' hA',
    TailSystem.hasStrands_cutDiagram hτ (hfine δ' hδ') A' hA'⟩, δ, hδ,
    TailSystem.hasStrands_cutDiagram hτ (hfine δ hδ) A' hA'⟩

end Tails


/-! ### A diagram with vertical ribbons on its right -/

section UnionCylinder

variable {A₁ B₁ X Y : Boundary V}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **A diagram with vertical ribbons on its right.** Let a diagram without coupons and without
annular ribbons lie to the left of a line of the square, and let the points of a boundary `W` lie
to the right of it. There is a diagram without coupons and without annular ribbons whose
ribbons are those of the diagram and the vertical ribbons over the points of `W`. -/
theorem exists_union_cylinder (E : Diagram A₁ B₁) (W : Boundary V) {c : ℝ}
    (hE : ∀ z ∈ E.figure.1, z.1.2.1 < c) (hW : ∀ a ∈ W.pts, c < a.1.2)
    (hE0 : E.graph.coupons = 0) (hann : ∀ r, E.graph.annular r = false)
    (hX : X.pts = A₁.pts ∪ W.pts) (hY : Y.pts = B₁.pts ∪ W.pts) :
    ∃ P : Diagram X Y, P.figure.1 = E.figure.1 ∪ W.cylinder.1 ∧ P.graph.coupons = 0 ∧
      ∀ r, P.graph.annular r = false := by
  have hdisj : Disjoint E.support W.cylinderDiagram.support := by
    rw [Set.disjoint_left]
    intro p hp hp'
    have h1 : p.2.1 < c := by
      rcases hp with hp | hp
      · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨z, hz, hzs⟩ := E.exists_mem_figure_fst_eq r hs
        rw [← hzs]
        exact hE z hz
      · obtain ⟨k, -⟩ := mem_iUnion.1 hp
        exact (Fin.cast hE0 k).elim0
    have h2 : c < p.2.1 := by
      rcases hp' with hp' | hp'
      · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp'
        obtain ⟨z, hz, hzs⟩ := W.cylinderDiagram.exists_mem_figure_fst_eq r hs
        rw [← hzs]
        exact W.lt_of_mem_cylinderDiagram hW hz
      · obtain ⟨k, -⟩ := mem_iUnion.1 hp'
        exact k.elim0
    linarith
  refine ⟨E.union W.cylinderDiagram hdisj hX hY, ?_, ?_, ?_⟩
  · rw [figure_union, ← W.figure_cylinderDiagram]
    rfl
  · show E.graph.coupons + 0 = 0
    rw [hE0]
  · have key : ∀ r : Fin (E.graph.ribbons + W.cylinderDiagram.graph.ribbons),
        Fin.addCases (motive := fun _ => Bool) E.graph.annular
          W.cylinderDiagram.graph.annular r = false := by
      intro r
      refine Fin.addCases (fun r => ?_) (fun r => ?_) r
      · rw [Fin.addCases_left]
        exact hann r
      · rw [Fin.addCases_right]
        rfl
    exact key

end UnionCylinder

/-! ### The value of an overlay -/

variable {M : Boundary V}

/-- **The value of an overlay.** Let a diagram `H` be a diagram `P` below the middle height of
the cube and a diagram `Q` above it, where `P` consists of vertical ribbons above the height
`1 / 2 - ε` and `Q` of vertical ribbons below the height `1 / 2 + ε`, and let the coupons of `H`
be the coupons of `P`, below `1 / 2 - ε`, and the coupons of `Q`, above `1 / 2 + ε`. Let `P` and
`H` have no annular ribbon, and let `Q` have, to the right of every line of the square, a cutting
whose tails stand upright up to a height above the middle. Then the three diagrams have cuttings
for which the value of `H` is the value of `P` followed by the value of `Q`. -/
theorem exists_cutting_val_eq_comp_of_overlay {P : Diagram A M} {Q : Diagram M B}
    {H : Diagram A B} (hA : A.IsCentred) (hM : M.IsCentred) (hB : B.IsCentred)
    (K₁ : P.CouponCopy H) (K₂ : Q.CouponCopy H)
    (hcov : ∀ c', (∃ c, K₁.coupon c = c') ∨ ∃ c, K₂.coupon c = c')
    (hne : ∀ c c', K₁.coupon c ≠ K₂.coupon c')
    (hannP : ∀ r, P.graph.annular r = false) (hannH : ∀ r, H.graph.annular r = false)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hP : ∀ z, 1 / 2 - ε ≤ z.1.2.2 → (z ∈ P.figure.1 ↔ z ∈ M.cylinder.1))
    (hPc : ∀ w ∈ P.figure.2, ∀ q, (w.1 q).2.2 < 1 / 2 - ε)
    (hQ : ∀ z, z.1.2.2 ≤ 1 / 2 + ε → (z ∈ Q.figure.1 ↔ z ∈ M.cylinder.1))
    (hQc : ∀ w ∈ Q.figure.2, ∀ q, 1 / 2 + ε < (w.1 q).2.2)
    (hR : ∀ z, z ∈ H.figure.1 ↔
      z.1.2.2 ≤ 1 / 2 ∧ z ∈ P.figure.1 ∨ 1 / 2 ≤ z.1.2.2 ∧ z ∈ Q.figure.1)
    (hup : ∀ b : ℝ, b < 1 → ∃ X₂ : Q.Cutting, (∀ c, b < X₂.tails.footLeft c) ∧
      ∃ ε₂ > 0, X₂.tails.IsUpright (1 / 2 + ε₂)) :
    ∃ (X₁ : P.Cutting) (X₂ : Q.Cutting) (X : H.Cutting),
      X.val hθ (H.plug θ) hA hB =
        X₁.val hθ (P.plug θ) hA hM ≫ X₂.val hθ (Q.plug θ) hM hB := by
  -- the coupons of `P` lie below the height `1 / 2 - ε`, those of `Q` above `1 / 2 + ε`
  have hsqP : ∀ c, ∀ q ∈ unitSquare, (P.plaque c q).2.2 < 1 / 2 - ε := fun c q hq =>
    hPc _ ⟨c, rfl⟩ ⟨q, hq⟩
  have hsqQ : ∀ c, ∀ q ∈ unitSquare, 1 / 2 + ε < (Q.plaque c q).2.2 := fun c q hq =>
    hQc _ ⟨c, rfl⟩ ⟨q, hq⟩
  -- a cutting of the lower diagram, and a line to the right of it
  obtain ⟨m, hm0, hm1, hm⟩ := A.exists_forall_snd_lt
  obtain ⟨X₁, -⟩ := P.exists_cutting hm (show m < (m + 1) / 2 by linarith) (by linarith)
    (by linarith)
  obtain ⟨b, hb0, hb1, hbA, hbM, hbP, hbτ, hbs⟩ := X₁.tails.exists_eventually_snd_lt
  -- a cutting of the upper diagram to the right of the line, with upright tails
  obtain ⟨X₂, hX₂, ε₂, hε₂, hup₂⟩ := hup b hb1
  -- a smaller `ε`
  obtain ⟨ε₀, hε₀, hε₀ε, hε₀₂⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε ∧ ε₀ ≤ ε₂ :=
    ⟨min ε ε₂, lt_min hε hε₂, min_le_left _ _, min_le_right _ _⟩
  -- the system of tails of the overlay
  have c₁ := TailSystem.isCopy_copyUnion_left K₁ K₂ hcov X₁.tails X₂.tails
  have c₂ := TailSystem.isCopy_copyUnion_right K₁ K₂ hcov X₁.tails X₂.tails hne
  generalize TailSystem.copyUnion K₁ K₂ hcov X₁.tails X₂.tails = τ at c₁ c₂
  -- the tails of `P` lie below the middle and to the left of the line, those of `Q` above the
  -- middle or to the right of the line
  have hr₁ : ∀ c, (X₁.tails c).chart '' (X₁.tails c).region ⊆
      {p : ℝ × ℝ × ℝ | p.2.2 < 1 / 2 ∧ p.2.1 < b} := by
    rintro c _ ⟨q, hq, rfl⟩
    exact ⟨(Tail.height_lt_of_mem_region (X₁.isMonotone c) (hsqP c) hq).trans (by linarith),
      hbτ c q hq⟩
  have hr₂ : ∀ c, (X₂.tails c).chart '' (X₂.tails c).region ⊆
      {p : ℝ × ℝ × ℝ | 1 / 2 < p.2.2 ∨ b < p.2.1} := by
    rintro c _ ⟨q, hq | hq, rfl⟩
    · left
      rw [(X₂.tails c).chart_eq q (by linarith [(X₂.tails c).margin_pos, hq.2.1])]
      linarith [hsqQ c q hq]
    · obtain ⟨y₁, hy₁, hv, hrow⟩ := hup₂ c
      obtain ⟨x, y⟩ := q
      rcases lt_or_ge y y₁ with hy | hy
      · right
        show b < ((X₂.tails c).chart (x, y)).2.1
        rw [(hv (x, y) hy).2]
        have := hX₂ c
        rw [TailSystem.footLeft] at this
        linarith [hq.1.1]
      · left
        have h1 := (X₂.isMonotone c).height_le hq.1 hy₁.1 hy hq.2.2
        linarith [hrow x hq.1]
  have hU : Disjoint {p : ℝ × ℝ × ℝ | p.2.2 < 1 / 2 ∧ p.2.1 < b}
      {p : ℝ × ℝ × ℝ | 1 / 2 < p.2.2 ∨ b < p.2.1} := by
    rw [Set.disjoint_left]
    rintro p ⟨h1, h2⟩ (h | h) <;> linarith
  have hs₁ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      H.strand r s ∈ {p : ℝ × ℝ × ℝ | p.2.2 < 1 / 2 ∧ p.2.1 < b} →
        ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, H.strand r s = P.strand r' s' := by
    intro r s hs hmem
    obtain ⟨z, hz, hzs⟩ := H.exists_mem_figure_fst_eq r hs
    rw [← hzs] at hmem ⊢
    rcases (hR z).1 hz with h | h
    · exact P.exists_strand_of_mem_figure h.2
    · exact absurd h.1 (not_le.2 hmem.1)
  have hs₂ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      H.strand r s ∈ {p : ℝ × ℝ × ℝ | 1 / 2 < p.2.2 ∨ b < p.2.1} →
        ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, H.strand r s = Q.strand r' s' := by
    intro r s hs hmem
    obtain ⟨z, hz, hzs⟩ := H.exists_mem_figure_fst_eq r hs
    rw [← hzs] at hmem ⊢
    rcases (hR z).1 hz with h | h
    · rcases hmem with h' | h'
      · exact absurd h.1 (not_le.2 h')
      · exact absurd (hbP z h.2) (not_lt.2 h'.le)
    · exact Q.exists_strand_of_mem_figure h.2
  have hfan : τ.IsFanClear :=
    c₁.isFanClear_union hcov c₂ X₁.isFanClear X₂.isFanClear hU hr₁ hr₂ hs₁ hs₂
  have hmono : ∀ c', (τ c').IsMonotone := c₁.isMonotone_union hcov c₂ X₁.isMonotone X₂.isMonotone
  have hcol : ∀ c', (τ c').column = H.tailColumn c' :=
    c₁.column_union hcov c₂ X₁.column_eq X₂.column_eq
  have hright : τ.IsRightFooted := fun a ha c' =>
    c₁.footLeft_union hcov c₂ (fun c => X₁.isRightFooted a ha c)
      (fun c => (hbA a ha).trans (hX₂ c)) c'
  -- the feet of `P` lie to the left of the line
  have hfoot₁ : ∀ c, ∀ x ∈ Icc ((X₁.tails c).column - (X₁.tails c).halfWidth)
      ((X₁.tails c).column + (X₁.tails c).halfWidth), (X₁.tails c).shift + x < b := by
    intro c x hx
    have h1 := hbτ c (x, -(X₁.tails c).depth) (Or.inr ⟨hx, ⟨le_rfl, by
      linarith [(X₁.tails c).margin_pos, (X₁.tails c).margin_lt]⟩⟩)
    rwa [(X₁.tails c).chart_foot _ (by simpa using (X₁.tails c).margin_pos)] at h1
  have hord : τ.IsFootOrder (X₁.order.map K₁.coupon ++ X₂.order.map K₂.coupon) := by
    refine c₁.isFootOrder_union hcov c₂ X₁.isFootOrder X₂.isFootOrder fun c c' => ?_
    have h1 := hfoot₁ c _ ⟨by linarith [(X₁.tails c).halfWidth_pos], le_rfl⟩
    have h2 := hX₂ c'
    rw [TailSystem.footRight]
    linarith
  -- one splicing width for the three systems
  have hsep₁ := X₁.isFanClear.isClear.isSeparated
  have hsep₂ := X₂.isFanClear.isClear.isSeparated
  have hsep := hfan.isClear.isSeparated
  obtain ⟨η₁, -, hf₁⟩ := TailSystem.exists_isFine hsep₁
  obtain ⟨η₂, -, hf₂⟩ := TailSystem.exists_isFine hsep₂
  obtain ⟨η, -, hf⟩ := TailSystem.exists_isFine hsep
  have hsqQ₀ : ∀ c, ∀ q ∈ unitSquare, 1 / 2 + ε₀ < (Q.plaque c q).2.2 := fun c q hq => by
    linarith [hsqQ c q hq]
  have hev := hf₁.and (hf₂.and (hf.and (c₁.eventually_spliceFigure_eq.and
    (c₂.eventually_spliceFigure_eq.and
      ((X₁.tails.eventually_spliceFigure_height_lt X₁.isMonotone hsqP).and
        ((X₂.tails.eventually_lt_height_splice hsqQ₀).and hbs))))))
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hδ₀' : (0 : ℝ) < δ₀ := hδ₀
  have hδ : δ₀ / 2 ∈ Ioo (0 : ℝ) δ₀ := ⟨by positivity, by linarith⟩
  obtain ⟨-, -, -, he₁, he₂, hlow, hsp₂, hside⟩ := hsub hδ
  have hfine₁ : ∀ δ ∈ Ioo 0 δ₀, X₁.tails.IsFine δ η₁ := fun δ hδ => (hsub hδ).1
  have hfine₂ : ∀ δ ∈ Ioo 0 δ₀, X₂.tails.IsFine δ η₂ := fun δ hδ => (hsub hδ).2.1
  have hfine : ∀ δ ∈ Ioo 0 δ₀, τ.IsFine δ η := fun δ hδ => (hsub hδ).2.2.1
  -- the feet of the upper diagram
  obtain ⟨W, hW, hcW⟩ := TailSystem.exists_boundary_pts_eq_feet hsep₂
  have hWb : ∀ a ∈ W.pts, b < a.1.2 := by
    rw [hW]
    rintro _ ⟨ℓ, rfl⟩
    have h1 := hX₂ ℓ.coupon
    rw [TailSystem.footLeft] at h1
    show b < (X₂.tails ℓ.coupon).shift + X₂.tails.legColumn ℓ
    linarith [(X₂.tails.legColumn_mem ℓ).1]
  -- the three cut diagrams
  have hcut₁ := TailSystem.isCut_cutDiagram hsep₁ hfine₁ hδ (X₁.tails.bottom hsep₁) rfl
  have hcut₂ := TailSystem.isCut_cutDiagram hsep₂ hfine₂ hδ (X₂.tails.bottom hsep₂) rfl
  have hcut := TailSystem.isCut_cutDiagram hsep hfine hδ (τ.bottom hsep) rfl
  have hfig₁ := TailSystem.figure_cutDiagram hsep₁ (hfine₁ _ hδ) (X₁.tails.bottom hsep₁) rfl
  have hfig₂ := TailSystem.figure_cutDiagram hsep₂ (hfine₂ _ hδ) (X₂.tails.bottom hsep₂) rfl
  have hfig := TailSystem.figure_cutDiagram hsep (hfine _ hδ) (τ.bottom hsep) rfl
  generalize X₁.tails.cutDiagram hsep₁ (hfine₁ _ hδ) (X₁.tails.bottom hsep₁) rfl = E₁
    at hcut₁ hfig₁
  generalize X₂.tails.cutDiagram hsep₂ (hfine₂ _ hδ) (X₂.tails.bottom hsep₂) rfl = E₂
    at hcut₂ hfig₂
  generalize τ.cutDiagram hsep (hfine _ hδ) (τ.bottom hsep) rfl = E at hcut hfig
  have hannE₁ : ∀ r, E₁.graph.annular r = false := by
    obtain ⟨-, -, δ, -, hE⟩ := hcut₁.exists_width
    rw [hE.1]
    exact hannP
  have hannE : ∀ r, E.graph.annular r = false := by
    obtain ⟨-, -, δ, -, hE⟩ := hcut.exists_width
    rw [hE.1]
    exact hannH
  -- the cut diagram of `P` with the vertical ribbons over the feet of `Q` on its right
  have hE₁b : ∀ z ∈ E₁.figure.1, z.1.2.1 < b := by
    intro z hz
    rw [hfig₁] at hz
    rcases hz with hz | hz
    · exact hbP z hz
    · obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 hz
      exact hside ℓ z hℓ
  have hX : (τ.bottom hsep).pts = (X₁.tails.bottom hsep₁).pts ∪ W.pts := by
    rw [TailSystem.bottom_pts, TailSystem.bottom_pts, c₁.feet_union hcov c₂, hW, union_assoc]
  have hY : (X₂.tails.bottom hsep₂).pts = M.pts ∪ W.pts := by
    rw [TailSystem.bottom_pts, hW]
  obtain ⟨P', hfigP', hP'0, hannP'⟩ := exists_union_cylinder E₁ W hE₁b hWb
    hcut₁.coupons_eq_zero hannE₁ hX hY
  -- the cut diagram of `H` is this diagram below the middle and the cut diagram of `Q` above
  have hε₀' : ε₀ < 1 / 2 := hε₀ε.trans_lt hε'
  obtain ⟨gP, gQ, gR⟩ := TailSystem.overlay_cut_figure (W := W) hε₀.le hR
    (fun z hz => hP z (by linarith)) (fun z hz => hQ z (by linarith)) K₁.leg K₂.leg
    (TailSystem.exists_leg_of_cover hcov) he₁ he₂
    (fun ℓ z hz => (hlow ℓ z hz).trans_le (by linarith))
    (fun z hz => TailSystem.mem_iUnion_spliceFigure_iff_mem_cylinder (hfine₂ _ hδ)
      X₂.isMonotone (by linarith) (hup₂.mono (by linarith)) hsqQ₀ hsp₂ hW hz)
    hY hfig₁ hfig₂ hfig hfigP'
  have hcA₁ := hcut₁.isCentred hA
  have hcM₂ := hcut₂.isCentred hM
  have hcA' := hcut.isCentred hA
  have hglue := freeVal_eq_of_overlay hθ hP'0 hcut₂.coupons_eq_zero hcut.coupons_eq_zero
    hcA' hcM₂ hB hannE hε₀ hε₀' gP gQ gR
  -- the value of the lower diagram with the vertical ribbons
  have hwA : (τ.bottom hsep).colWord = (X₁.tails.bottom hsep₁).colWord ++ W.colWord := by
    refine Boundary.colWord_eq_append hX (c := b) ?_ hWb
    rintro a (ha | ⟨ℓ, rfl⟩)
    · exact hbA a ha
    · exact hfoot₁ ℓ.coupon _ ⟨(X₁.tails.legColumn_mem ℓ).1.le, (X₁.tails.legColumn_mem ℓ).2.le⟩
  have hwB : (X₂.tails.bottom hsep₂).colWord = M.colWord ++ W.colWord :=
    Boundary.colWord_eq_append hY hbM hWb
  have hadd := cval_tangleClass_union_cylinder hθ hfigP' hb0 hb1.le hE₁b hWb
    hcut₁.coupons_eq_zero hP'0 hcA' hcM₂ hcA₁ hM hcW hannP' hwA hwB
  -- the plugs
  have hAF := X₁.tails.colWord_eq X₁.isFootOrder X₁.isRightFooted
    (A' := X₁.tails.bottom hsep₁) rfl
  have hMG := X₂.tails.colWord_eq X₂.isFootOrder X₂.isRightFooted
    (A' := X₂.tails.bottom hsep₂) rfl
  have hAH := τ.colWord_eq hord hright (A' := τ.bottom hsep) rfl
  have key := plugVal_stack hθ K₁.coupon K₂.coupon K₁.footWord_eq K₂.footWord_eq (P.plug θ)
    (Q.plug θ) (H.plug θ) (K₁.plug_eq θ) (K₂.plug_eq θ) X₁.order X₂.order hAF hMG hAH hwA hwB
    hcut₁.coupons_eq_zero hcut₂.coupons_eq_zero hcut.coupons_eq_zero hP'0 hcA₁ hcA' hcM₂ hM hB
    hglue hadd
  exact ⟨⟨X₁.tails, X₁.order, _, E₁, X₁.isFanClear, X₁.isMonotone, X₁.column_eq,
      X₁.isRightFooted, X₁.isFootOrder, hcut₁, hAF⟩,
    ⟨X₂.tails, X₂.order, _, E₂, X₂.isFanClear, X₂.isMonotone, X₂.column_eq,
      X₂.isRightFooted, X₂.isFootOrder, hcut₂, hMG⟩,
    ⟨τ, _, _, E, hfan, hmono, hcol, hright, hord, hcut, hAH⟩, key⟩

end Diagram

end RibbonGraphB

end
