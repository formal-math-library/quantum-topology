import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.Knot.Diagram.MorseMove
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SlabAgreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableMorse
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Matched
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Reparam
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ColumnCut

/-!
# Elementary columns and changes of drawing

An elementary column has over its disc an isotopy of descending tangles, or one non-degenerate
critical point between such. Two drawings of one slice are matched by exactly one relabelling
that keeps all places. These are the pieces out of which values of stretches are built, whatever
the theory that gives them morphisms.

## Main definitions

* `LinkCobordism.IsElementaryColumn`: the columns, with their degrees;
* `LinkCobordism.IsSmallColumn`: small columns, about an event or far from the picture;
* `LinkCobordism.IsRedrawing`: two drawings of one slice.

## Main results

* `LinkCobordism.isElementaryColumn_of_missed`, `LinkCobordism.IsElementaryColumn.congr`;
* `LinkCobordism.IsMorseWindow.exists_stable_column`;
* `LinkCobordism.exists_redrawing`, `LinkCobordism.IsRedrawing.relabelling_unique`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open LinkHomology

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- A column of degree `d` over whose disc an isotopy of descending tangles takes place (`d = 0`),
a birth or a death (`d = 1`), or a saddle (`d = -1`). -/
structure IsElementaryColumn (centre : ℝ × ℝ) (radius a b : ℝ) (d : ℤ) : Prop
    extends T.IsColumn centre radius a b where
  /-- The kind of the column. -/
  kind : (d = 0 ∧ T.IsIsotopyWindow centre radius a b) ∨
    T.IsMorseWindow centre radius a b ∧ ∀ p ∈ T.columnPiece centre radius a b,
      T.IsCriticalPoint p →
        (d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
            IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
          d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
            ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p)


/-- A column of a size below `δ` whose disc either has its centre at the place of an event of the
interval or misses the picture at a distance at least `R` from the origin. -/
def IsSmallColumn (δ R : ℝ) (centre : ℝ × ℝ) (radius s t : ℝ) : Prop :=
  radius < δ ∧ t - s < δ ∧
    ((∃ τ ∈ Ioo s t, ¬ T.IsGenericOver τ {centre}) ∨
      R ≤ ‖centre‖ ∧ ∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc centre radius)

variable {T} in
theorem IsSmallColumn.mono {δ δ' R R' : ℝ} (hδ : δ ≤ δ') (hR : R' ≤ R) {centre : ℝ × ℝ}
    {radius s t : ℝ} (h : T.IsSmallColumn δ R centre radius s t) :
    T.IsSmallColumn δ' R' centre radius s t :=
  ⟨h.1.trans_le hδ, h.2.1.trans_le hδ, h.2.2.imp id (And.imp hR.trans id)⟩

variable {T} {X Y Z : DrawnDiagram} {c : ℝ × ℝ} {r a b t : ℝ}

/-- Over a missed disc every slice is the descending tangle without pieces. -/
theorem isSteadilyDescendingOver_of_missed {t : ℝ}
    (hout : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p ∉ roundDisc c r) :
    T.IsSteadilyDescendingOver t c r 0 :=
  ⟨0, ∅, Fin.elim0, rfl,
    { continuousOn := fun i => i.elim0
      cover := Set.ext fun _ => ⟨fun hx => absurd hx.2 (hout _ hx.1 rfl),
        fun hx => (mem_iUnion.1 hx).choose.elim0⟩
      eq_imp := fun i => i.elim0
      closed_eq := fun i => i.elim0
      rim := fun i => i.elim0
      later_higher := fun i => i.elim0 },
    fun i => i.elim0⟩

/-- A column over a disc that the surface misses is elementary, of degree zero. -/
theorem isElementaryColumn_of_missed (hcol : T.IsColumn c r a b)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc c r) :
    T.IsElementaryColumn c r a b 0 where
  toIsColumn := hcol
  kind := .inl ⟨rfl,
    { toIsWindow := hcol.isWindow
      regular := fun p hp => absurd hp.2.1 (hout p hp.1 hp.2.2)
      descending_start := isSteadilyDescendingOver_of_missed fun p hp hpt =>
        hout p hp (hpt.symm ▸ left_mem_Icc.2 hcol.lt.le)
      descending_end := isSteadilyDescendingOver_of_missed fun p hp hpt =>
        hout p hp (hpt.symm ▸ right_mem_Icc.2 hcol.lt.le) }⟩

/-- A Morse window in a column stays an elementary column, of degree one at an extremum of the
time and minus one at a saddle. -/
theorem IsMorseWindow.exists_stable_column (h : T.IsMorseWindow c r a b)
    (hcol : T.IsColumn c r a b) {d : ℤ}
    (hd : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → S.IsElementaryColumn c r a b d := by
  obtain ⟨ε₁, hε₁, hwin⟩ := h.exists_stable_kind
  obtain ⟨ε₂, hε₂, hcol'⟩ := hcol.exists_stable
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw S hS => ?_⟩
  obtain ⟨hwin', hkind⟩ := hwin w (hw.mono (min_le_left _ _)) S hS a b hcol.subset
    (by simpa using hε₁.le) (by simpa using hε₁.le) id id
  obtain ⟨p, hp, hnd, -⟩ := h.exists_critical
  exact
    { toIsColumn := hcol' w (hw.mono (min_le_right _ _)) S hS
      kind := .inr ⟨hwin', fun q hq hqc => by
        obtain ⟨hmin, hmax⟩ := hkind p hp hnd.1 q hq hqc
        rw [hmin, hmax]
        exact hd p hp hnd.1⟩ }

section congr

variable {K₀ K₁ : Link} {T' : LinkCobordism K₀ K₁} {l l' : ℝ}
  (h : ∀ p u v, p.2 ∈ Ioo l l' → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v))
include h

/-- The same elementary columns. -/
theorem IsElementaryColumn.congr {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ} (hI : Icc a b ⊆ Ioo l l')
    (hc : T.IsElementaryColumn c r a b d) : T'.IsElementaryColumn c r a b d where
  toIsColumn := hc.toIsColumn.congr h hI
  kind := by
    rcases hc.kind with ⟨hd, hw⟩ | ⟨hw, hk⟩
    · exact .inl ⟨hd, hw.congr h hI⟩
    · refine .inr ⟨hw.congr h hI, fun p hp hcrit => ?_⟩
      simp only [IsLocalMinOn, IsLocalMaxOn, nhdsWithin_eq_of_slab h (hI hp.2.2)]
      exact hk p (columnPiece_eq_of_slab h hI ▸ hp)
        ((isCriticalPoint_iff_of_slab h (hI hp.2.2)).1 hcrit)

end congr

/-- Two drawings of one slice, matched by the relabelling `M`. -/
structure IsRedrawing (X Y : DrawnDiagram) (M : X.diagram.Relabelling Y.diagram) : Prop where
  /-- The links have the same points. -/
  image_eq : X.link.image = Y.link.image
  /-- The links differ by an orientation preserving change of parameters. -/
  exists_reparam : ∃ (e : Fin X.link.numComponents ≃ Fin Y.link.numComponents)
    (g : Fin X.link.numComponents → CircleReparam),
      ∀ i u, X.link.curve i u = Y.link.curve (e i) ((g i).toFun u)
  /-- Crossings keep their places. -/
  crossingPoint_eq : ∀ c, Y.drawing.crossingPoint (M.crossing c) = X.drawing.crossingPoint c
  /-- Free circles keep their places. -/
  circleSet_eq : ∀ z, Y.drawing.circleSet (M.circle z) = X.drawing.circleSet z

/-- A drawing is a redrawing of itself. -/
theorem isRedrawing_self (M : X.diagram.Relabelling X.diagram) (hc : M.crossing = Equiv.refl _)
    (hk : M.circle = Equiv.refl _) : IsRedrawing X X M :=
  ⟨rfl, ⟨.refl _, fun _ => .id, fun _ _ => rfl⟩, fun c => by rw [hc]; rfl,
    fun z => by rw [hk]; rfl⟩

/-- Two changes of drawing make one. -/
theorem IsRedrawing.trans {M : X.diagram.Relabelling Y.diagram}
    {N : Y.diagram.Relabelling Z.diagram} {P : X.diagram.Relabelling Z.diagram}
    (hM : IsRedrawing X Y M) (hN : IsRedrawing Y Z N)
    (hc : ∀ c, P.crossing c = N.crossing (M.crossing c))
    (hk : ∀ z, P.circle z = N.circle (M.circle z)) : IsRedrawing X Z P :=
  ⟨hM.image_eq.trans hN.image_eq,
    let ⟨e, g, hg⟩ := hM.exists_reparam
    let ⟨e', g', hg'⟩ := hN.exists_reparam
    ⟨e.trans e', fun i => (g i).trans (g' (e i)), fun i u => (hg i u).trans (hg' _ _)⟩,
    fun c => by rw [hc, hN.crossingPoint_eq, hM.crossingPoint_eq],
    fun z => by rw [hk, hN.circleSet_eq, hM.circleSet_eq]⟩

/-- The composite of two relabellings. -/
def relabellingComp (M : X.diagram.Relabelling Y.diagram)
    (N : Y.diagram.Relabelling Z.diagram) : X.diagram.Relabelling Z.diagram where
  crossing := M.crossing.trans N.crossing
  circle := M.circle.trans N.circle
  isPositive_eq c := (N.isPositive_eq _).trans (M.isPositive_eq c)
  edge_eq x := by
    have h := congrArg (Prod.map N.crossing id) (M.edge_eq x)
    rw [N.edge_eq] at h
    exact h

/-- Two drawings of one slice are matched by one relabelling only. -/
theorem IsRedrawing.relabelling_unique {M N : X.diagram.Relabelling Y.diagram}
    (hM : IsRedrawing X Y M) (hN : IsRedrawing X Y N) : M = N := by
  obtain ⟨mc, mk, mp, me⟩ := M
  obtain ⟨nc, nk, np, ne⟩ := N
  obtain rfl : mc = nc := Equiv.ext fun c =>
    Y.drawing.crossingPoint_injective ((hM.crossingPoint_eq c).trans (hN.crossingPoint_eq c).symm)
  obtain rfl : mk = nk := Equiv.ext fun z =>
    Y.drawing.circleSet_injective ((hM.circleSet_eq z).trans (hN.circleSet_eq z).symm)
  rfl

/-- Two drawings of one slice are matched by a relabelling that keeps all places. -/
theorem exists_redrawing {X Y : DrawnDiagram} (hX : T.IsSliceAt t X.link)
    (hY : T.IsSliceAt t Y.link) :
    ∃ M : X.diagram.Relabelling Y.diagram, IsRedrawing X Y M := by
  obtain ⟨e, g, hg⟩ : ∃ (e : Fin X.link.numComponents ≃ Fin Y.link.numComponents)
      (g : Fin X.link.numComponents → CircleReparam),
      ∀ i u, X.link.curve i u = Y.link.curve (e i) ((g i).toFun u) := hX.exists_reparam hY
  have H : ∀ i u, Y.link.curve (e i) ((g i).toFun u) = X.link.curve i u :=
    fun i u => (hg i u).symm
  obtain ⟨M, hs, hf⟩ := (X.drawing.reparam H).exists_isMatched Y.drawing
  refine ⟨M, hX.1.symm.trans hY.1, ⟨e, g, hg⟩, fun c => ?_, fun z => ?_⟩
  · rw [← X.drawing.crossingPoint_reparam H c]
    exact congrArg (fun p : Fin Y.link.numComponents × ℝ => Y.link.shadow p.1 p.2) (hs c true)
  · show range (Y.link.curve (Y.drawing.freeCircle (M.circle z)).1) =
      range (X.link.curve (X.drawing.freeCircle z).1)
    rw [hf z]
    refine Set.ext fun v => ⟨fun ⟨w, hw⟩ => ?_, fun ⟨u, hu⟩ => ⟨_, (H _ u).trans hu⟩⟩
    obtain ⟨u, rfl⟩ := (g (X.drawing.freeCircle z).1).surjective w
    exact ⟨u, (H _ u).symm.trans hw⟩

/-- Every slice of general position inside the slab has a drawing. -/
theorem exists_drawnDiagram (ht : t ∈ Icc (0 : ℝ) 1) (h : T.IsGenericOver t univ) :
    ∃ X : DrawnDiagram, T.IsSliceAt t X.link :=
  let ⟨D, L, hL, ⟨V⟩⟩ := T.exists_drawing_of_isGenericOver ht h
  ⟨⟨L, D, V⟩, hL⟩

end Canon.LinkCobordism
