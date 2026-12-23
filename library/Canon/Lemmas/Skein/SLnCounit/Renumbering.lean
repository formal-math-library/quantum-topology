/-
Renumbering a drawing does not change its value.
-/
import Canon.Lemmas.Skein.SLnCounit.Value
import Canon.Lemmas.Skein.SLnCounit.ValuesEntry
import Canon.Lemmas.Skein.SLnCounit.WebReadingChange

/-!
# Renumbered drawings

A renumbering of a net carries drawings and choices of the second net to the first.  The legs at
a vertex come in the order of their angles, so the resolved diagrams at one size have the same
figure, and the values of the two drawings agree.

## Main definitions

* `Skein.SLnCounit.Net.Renumbering.pullDrawing`, `Skein.SLnCounit.Net.Renumbering.pullChoice`.

## Main results

* `Skein.SLnCounit.Net.Renumbering.topBoundary_eq`: the boundaries on the top agree.
* `Skein.SLnCounit.Net.Renumbering.drawingVal_pull`: the values agree.
* `Skein.SLnCounit.Net.Renumbering.entry_drawingVal_pull`: the entries agree.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

variable {n : ℕ} {N N' : Net n}

/-- The reading of a drawing of a web is a reading of a web. -/
theorem Drawing.IsGood.isWeb_reading {D : Drawing N} (h : D.IsGood) : D.reading.IsWeb where
  toIsEmbedded := h.embedded
  toIsPlaced := h.placed
  loop_continuous i := (h.loop_contDiff i).continuous_deriv (by simp)
  loopFraming_continuous i := (h.loopFraming_contDiff i).continuous
  loop_hasDeriv i s := ((h.loop_contDiff i).differentiable (by simp) s).hasDerivAt
  edge_continuous j := ((h.edge_contDiff j).continuous_deriv (by simp)).continuousOn
  edgeFraming_continuous j := (h.edgeFraming_contDiff j).continuous.continuousOn
  edge_hasDeriv j s _ :=
    ((h.edge_contDiff j).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt

namespace Net.Renumbering

variable (r : N.Renumbering N')

/-- A drawing of the second net as one of the first. -/
def pullDrawing (D : Drawing N') : Drawing N where
  loop i := D.loop (r.loops i)
  loopFraming i := D.loopFraming (r.loops i)
  edge j := D.edge (r.edges j)
  edgeFraming j := D.edgeFraming (r.edges j)

/-- A choice for the second net as one for the first. -/
def pullChoice (C : Choice N') : Choice N where
  up c := C.up (r.vertices c)
  angle x := C.angle (r.edges x.1, x.2)

/-- **Renumbering keeps drawings of webs.** -/
theorem isGood_pullDrawing {D : Drawing N'} (hD : D.IsGood) : (r.pullDrawing D).IsGood where
  loop_contDiff i := hD.loop_contDiff _
  loopFraming_contDiff i := hD.loopFraming_contDiff _
  edge_contDiff j := hD.edge_contDiff _
  edgeFraming_contDiff j := hD.edgeFraming_contDiff _
  placed := (r.isWeb_pull hD.isWeb_reading).toIsPlaced
  embedded := (r.isWeb_pull hD.isWeb_reading).toIsEmbedded
  straight := hD.straight.imp fun _ h => ⟨h.1, fun x => h.2 (r.edges x.1, x.2)⟩
  end_outward i := by
    have h := hD.end_outward (Fin.cast r.ends_eq i)
    rw [r.freeEnd_eq] at h
    exact h

/-- Renumbering keeps adapted choices. -/
theorem isAdapted_pullChoice {D : Drawing N'} {C : Choice N'} (hC : C.IsAdapted D) :
    (r.pullChoice C).IsAdapted (r.pullDrawing D) where
  up_pos _ := hC.up_pos _
  cross_ne_zero x c h := hC.cross_ne_zero (r.edges x.1, x.2) _ ((r.attach_inr_iff x c).2 h)
  speed_pos x c h := hC.speed_pos (r.edges x.1, x.2) _ ((r.attach_inr_iff x c).2 h)
  coord_eq x c h := hC.coord_eq (r.edges x.1, x.2) _ ((r.attach_inr_iff x c).2 h)
  window x y c hx hy hxy := hC.window (r.edges x.1, x.2) (r.edges y.1, y.2) _
    ((r.attach_inr_iff x c).2 hx) ((r.attach_inr_iff y c).2 hy)
    fun e => hxy (Prod.ext (r.edges.injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2)

variable {D : Drawing N'} {C : Choice N'}

/-- **The legs at a vertex keep their order**, which is that of their angles. -/
theorem legOrder_pullChoice (hC : C.IsAdapted D) (c : Fin N.vertices) (k : Fin n) :
    (C.legOrder (r.vertices c) k).1 =
      (r.edges ((r.pullChoice C).legOrder c k).1.1, ((r.pullChoice C).legOrder c k).1.2) := by
  set f : Fin n → Fin N'.edges × Bool := fun k =>
    (r.edges ((r.pullChoice C).legOrder c k).1.1, ((r.pullChoice C).legOrder c k).1.2) with hf
  set g : Fin n → Fin N'.edges × Bool := fun k => (C.legOrder (r.vertices c) k).1 with hg
  have hfinj : Function.Injective f := fun a b e => ((r.pullChoice C).legOrder c).injective
    (Subtype.ext (Prod.ext (r.edges.injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2))
  have hginj : Function.Injective g := fun a b e =>
    (C.legOrder (r.vertices c)).injective (Subtype.ext e)
  have hfmem : ∀ k, N'.attach (f k) = .inr (r.vertices c) := fun k =>
    (r.attach_inr_iff _ c).2 ((r.pullChoice C).legOrder c k).2
  have hgmem : ∀ k, N'.attach (g k) = .inr (r.vertices c) := fun k =>
    (C.legOrder (r.vertices c) k).2
  have hrange : range f = range g := by
    refine Set.ext fun y => ⟨fun ⟨a, ha⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
    · exact ⟨(C.legOrder (r.vertices c)).symm ⟨y, ha ▸ hfmem a⟩, by simp [hg]⟩
    · have hy : N.attach (r.edges.symm y.1, y.2) = .inr c := by
        refine (r.attach_inr_iff _ c).1 ?_
        rw [Equiv.apply_symm_apply, Prod.mk.eta]
        exact hb ▸ hgmem b
      exact ⟨((r.pullChoice C).legOrder c).symm ⟨(r.edges.symm y.1, y.2), hy⟩, by simp [hf]⟩
  have hmono : ∀ {h : Fin n → Fin N'.edges × Bool}, Function.Injective h →
      (∀ k, N'.attach (h k) = .inr (r.vertices c)) → Monotone (fun k => C.angle (h k)) →
      StrictMono fun k => C.angle (h k) := fun {h} hi hm hmon =>
    hmon.strictMono_of_injective fun a b e => hi
      (by_contra fun hne => (hC.window _ _ _ (hm a) (hm b) hne).1 e)
  have key : (fun k => C.angle (g k)) = fun k => C.angle (f k) := by
    refine ((hmono hginj hgmem (C.monotone_angle_legOrder _)).range_inj
      (hmono hfinj hfmem ((r.pullChoice C).monotone_angle_legOrder c))).1 ?_
    rw [range_comp' C.angle g, range_comp' C.angle f, hrange]
  exact by_contra fun hne =>
    (hC.window _ _ _ (hgmem k) (hfmem k) hne).1 (congrFun key k)

/-- The slopes of the legs agree. -/
theorem slope_pullChoice (hC : C.IsAdapted D) (c : Fin N.vertices) (x : Fin N.edges × Bool)
    (h : N.attach x = .inr c)
    (h' : N'.attach (r.edges x.1, x.2) = .inr (r.vertices c)) :
    (r.pullChoice C).slope c x h = C.slope (r.vertices c) (r.edges x.1, x.2) h' := by
  unfold Choice.slope
  congr 1
  refine ((Equiv.symm_apply_eq _).2 (Subtype.ext ?_)).symm
  rw [r.legOrder_pullChoice hC c]
  simp

/-- The slots of the end points agree. -/
theorem slot_cast (i : Fin N.ends) : slot N'.ends (Fin.cast r.ends_eq i) = slot N.ends i := by
  simp [slot, r.ends_eq]

/-- The pieces at the ends agree. -/
theorem endPiece_pull (hC : C.IsAdapted D) (η : ℝ) (x : Fin N.edges × Bool) (u : ℝ) :
    endPiece (r.pullDrawing D) (r.pullChoice C) η x u =
      endPiece D C η (r.edges x.1, x.2) u := by
  cases h : N.attach x with
  | inl i =>
    rw [endPiece_of_inl _ _ η h, endPiece_of_inl _ _ η ((r.attach_inl_iff x i).2 h), r.slot_cast]
    rfl
  | inr c =>
    rw [endPiece_of_inr _ _ η h, endPiece_of_inr _ _ η ((r.attach_inr_iff x c).2 h),
      r.slope_pullChoice hC c x h ((r.attach_inr_iff x c).2 h)]
    rfl

/-- The framings of the pieces at the ends agree. -/
theorem endPieceFraming_pull (x : Fin N.edges × Bool) (u : ℝ) :
    endPieceFraming (r.pullDrawing D) x u = endPieceFraming D (r.edges x.1, x.2) u := by
  cases h : N.attach x with
  | inl i =>
    rw [endPieceFraming_of_inl _ h, endPieceFraming_of_inl _ ((r.attach_inl_iff x i).2 h)]
    rfl
  | inr c =>
    rw [endPieceFraming_of_inr _ h, endPieceFraming_of_inr _ ((r.attach_inr_iff x c).2 h)]
    rfl

/-- The starting times agree. -/
theorem startTime_pull (x : Fin N.edges × Bool) :
    startTime (r.pullDrawing D) x = startTime D (r.edges x.1, x.2) := by
  unfold startTime
  cases h : N.attach x with
  | inl i =>
    rw [(r.attach_inl_iff x i).2 h]
    rfl
  | inr c => rw [(r.attach_inr_iff x c).2 h]

/-- The parameters of the edges agree. -/
theorem edgeTime_pull (j : Fin N.edges) (σ : ℝ) :
    edgeTime (r.pullDrawing D) j σ = edgeTime D (r.edges j) σ := by
  simp only [edgeTime, r.startTime_pull]

/-- The resolved edges agree. -/
theorem resolvedEdge_pull (hC : C.IsAdapted D) (η : ℝ) (j : Fin N.edges) (s : ℝ) :
    resolvedEdge (r.pullDrawing D) (r.pullChoice C) η j s =
      resolvedEdge D C η (r.edges j) s := by
  simp only [resolvedEdge, r.endPiece_pull hC]
  rfl

/-- The resolved framings agree. -/
theorem resolvedFraming_pull (η : ℝ) (j : Fin N.edges) (s : ℝ) :
    resolvedFraming (r.pullDrawing D) η j s = resolvedFraming D η (r.edges j) s := by
  simp only [resolvedFraming, r.endPieceFraming_pull]
  rfl

variable [NeZero n]

/-- The squares of the coupons agree. -/
theorem resolvedPlaque_pull (hD : D.IsGood) (η : ℝ) (c : Fin N.vertices) (q : ℝ × ℝ) :
    resolvedPlaque (r.pullDrawing D) (r.pullChoice C) η c q =
      resolvedPlaque D C η (r.vertices c) q := by
  obtain ⟨h₁, h₂⟩ := pos_eq_vertexPos hD.placed
    ((r.attach_inr_iff _ c).2 (N.legEquiv c 0).2)
  unfold resolvedPlaque
  rw [← h₁, ← h₂]
  rfl

open SLnSkein

variable {R : Type u} [CommRing R] (v : Rˣ)

omit [NeZero n] in
/-- The kinds of the vertices agree. -/
theorem kind_vertices (hn : n ≠ 0) (c : Fin N.vertices) : N'.kind (r.vertices c) = N.kind c := by
  obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero ((N.card_legs c).trans_ne hn)
  exact (N'.side_eq _ _ ((r.attach_inr_iff x c).2 hx)).symm.trans (N.side_eq x c hx)

omit [NeZero n] in
include r in
/-- **The end points on the top are the same.** -/
theorem topBoundary_eq : topBoundary (R := R) v N = topBoundary v N' := by
  have key : ∀ (A B : Boundary (VectorCat R n v)), A.pts = B.pts → A = B := by
    rintro ⟨p, _, _, _, _⟩ ⟨q, _, _, _, _⟩ (rfl : p = q)
    rfl
  refine key _ _ (Set.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.cast r.ends_eq i, by simp [r.freeEnd_eq, r.slot_cast]⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = Fin.cast r.ends_eq i := ⟨Fin.cast r.ends_eq.symm k, by simp⟩
    exact ⟨i, by simp [r.freeEnd_eq, r.slot_cast]⟩

/-- The numbering of the ribbons of the resolved diagrams. -/
def ribbons : Fin (N.loops + N.edges) ≃ Fin (N'.loops + N'.edges) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr r.loops r.edges)).trans finSumFinEquiv

omit [NeZero n] in
/-- The image of a loop. -/
@[simp]
theorem ribbons_castAdd (i : Fin N.loops) :
    r.ribbons (Fin.castAdd N.edges i) = Fin.castAdd N'.edges (r.loops i) := by
  simp [ribbons]

omit [NeZero n] in
/-- The image of an edge. -/
@[simp]
theorem ribbons_natAdd (j : Fin N.edges) :
    r.ribbons (Fin.natAdd N.loops j) = Fin.natAdd N'.loops (r.edges j) := by
  simp [ribbons]

omit [NeZero n] in
/-- Diagrams between the same boundaries with the same figure have the same entries. -/
theorem presentedVal_comp_eqToHom {C₀ : Type*} [Category C₀] [Preadditive C₀]
    [MonoidalCategory C₀] [MonoidalPreadditive C₀] [BraidedCategory C₀] [RightRigidCategory C₀]
    {θ : 𝟭 C₀ ≅ 𝟭 C₀} (hθ : TensorCat.IsRibbon θ) {A B B' : Boundary C₀} (e : B = B')
    {T : Diagram A B} {T' : Diagram A B'} (h : T.figure = T'.figure) (hA : A.IsCentred)
    (hB : B.IsCentred) (hB' : B'.IsCentred) :
    T.presentedVal hθ hA hB ≫ eqToHom (congrArg Boundary.evalObj e) =
      T'.presentedVal hθ hA hB' := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  exact Diagram.presentedVal_eq_of_figure_eq hθ hA hB h

omit [NeZero n] in
/-- A morphism after two transports gives the same arrow. -/
theorem arrow_eqToHom_comp {C₀ : Type*} [Category C₀] {X X' Y Z : C₀} (e : X = Y) (e' : X' = Y)
    (g : Y ⟶ Z) : Arrow.mk (eqToHom e ≫ g) = Arrow.mk (eqToHom e' ≫ g) := by
  subst e
  subst e'
  rfl

/-- The colours of corresponding coupons agree. -/
theorem arrow_coupon_pull (c : Fin N.vertices) :
    Arrow.mk ((resolvedColouring (R := R) v (r.pullChoice C)).coupon c) =
      Arrow.mk ((resolvedColouring (R := R) v C).coupon (r.vertices c)) := by
  have key : ∀ (b b' : Bool), b = b' →
      ∀ {X X' : VectorCat R n v}
        (e : X = tensorList (List.replicate n (⟨.gen b⟩ : VectorCat R n v)))
        (e' : X' = tensorList (List.replicate n (⟨.gen b'⟩ : VectorCat R n v))),
      Arrow.mk (eqToHom e ≫ (listPowIso n v b n).hom ≫ vertexColour v b) =
        Arrow.mk (eqToHom e' ≫ (listPowIso n v b' n).hom ≫ vertexColour v b') := by
    rintro b _ rfl X X' e e'
    exact arrow_eqToHom_comp e e' _
  exact key _ _ (by rw [r.kind_vertices (NeZero.ne n)]) (baseColour_resolvedGraph v _ c)
    (baseColour_resolvedGraph v C (r.vertices c))

/-- **The resolved diagrams have the same figure.** -/
theorem figure_eq (hD : D.IsGood) (hC : C.IsAdapted D) {η : ℝ}
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v (r.pullDrawing D) (r.pullChoice C) η)
    {T' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N')}
    (hT' : T'.shape = resolvedShape v D C η) : T.figure = T'.figure := by
  rw [← T.ofShape_eq _ hT, ← T'.ofShape_eq _ hT']
  have hs : ∀ a : Fin (N.loops + N.edges),
      (Fin.addCases (fun i => (r.pullDrawing D).loop i) (fun j σ => resolvedEdge (r.pullDrawing D)
          (r.pullChoice C) η j (edgeTime (r.pullDrawing D) j σ)) a : ℝ → ℝ × ℝ × ℝ) =
        Fin.addCases (fun i => D.loop i) (fun j σ => resolvedEdge D C η j (edgeTime D j σ))
          (r.ribbons a) ∧
      (Fin.addCases (fun i => (r.pullDrawing D).loopFraming i) (fun j σ =>
          resolvedFraming (r.pullDrawing D) η j (edgeTime (r.pullDrawing D) j σ)) a :
            ℝ → ℝ × ℝ × ℝ) =
        Fin.addCases (fun i => D.loopFraming i)
          (fun j σ => resolvedFraming D η j (edgeTime D j σ)) (r.ribbons a) := fun a => by
    induction a using Fin.addCases with
    | left i =>
      simp only [r.ribbons_castAdd, Fin.addCases_left]
      exact ⟨rfl, rfl⟩
    | right j =>
      simp only [r.ribbons_natAdd, Fin.addCases_right, r.resolvedEdge_pull hC,
        r.resolvedFraming_pull, r.edgeTime_pull, and_self]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨a, s, hs', α, hα, β, hβ, γ, rfl⟩
    exact ⟨r.ribbons a, s, hs', α, hα, β, hβ, γ, by
      simp only [Diagram.ofShape, Shape.strand, Shape.framing, resolvedShape, Shape.mk]
      rw [(hs a).1, (hs a).2]
      rfl⟩
  · rintro ⟨a', s, hs', α, hα, β, hβ, γ, rfl⟩
    obtain ⟨a, rfl⟩ := r.ribbons.surjective a'
    exact ⟨a, s, hs', α, hα, β, hβ, γ, by
      simp only [Diagram.ofShape, Shape.strand, Shape.framing, resolvedShape, Shape.mk]
      rw [(hs a).1, (hs a).2]
      rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨r.vertices c, Prod.ext (funext fun q => (r.resolvedPlaque_pull hD η c q.1).symm)
      (r.arrow_coupon_pull v c).symm⟩
  · rintro ⟨c', rfl⟩
    obtain ⟨c, rfl⟩ := r.vertices.surjective c'
    exact ⟨c, Prod.ext (funext fun q => r.resolvedPlaque_pull hD η c q.1)
      (r.arrow_coupon_pull v c)⟩

/-- **Renumbering a drawing does not change its value.** -/
theorem drawingVal_pull (hD : D.IsGood) (hC : C.IsAdapted D) :
    drawingVal v (r.pullDrawing D) (r.pullChoice C) ≫
        eqToHom (congrArg Boundary.evalObj (r.topBoundary_eq (R := R) v)) =
      drawingVal v D C := by
  obtain ⟨δ, ρ, h⟩ := drawingVal_eq v (r.isGood_pullDrawing hD) (r.isAdapted_pullChoice hC)
  obtain ⟨δ', ρ', h'⟩ := drawingVal_eq v hD hC
  obtain ⟨η, ⟨hfit, hval⟩, hfit', hval'⟩ := (h.and h').exists
  obtain ⟨T, hT⟩ := hfit.exists_diagram v
  obtain ⟨T', hT'⟩ := hfit'.exists_diagram v
  rw [← hval, ← hval', shapeVal_eq v hT, shapeVal_eq v hT']
  exact presentedVal_comp_eqToHom _ (r.topBoundary_eq v) (r.figure_eq v hD hC hT hT') _ _ _

/-- The entries of the values agree. -/
theorem entry_drawingVal_pull (hD : D.IsGood) (hC : C.IsAdapted D) (a b : List (Fin n)) :
    entry (drawingVal v (r.pullDrawing D) (r.pullChoice C)) a b =
      entry (drawingVal v D C) a b := by
  rw [← r.drawingVal_pull v hD hC, (Preserves.eqToHom _).entry_comp_right]

end Net.Renumbering

end Skein.SLnCounit

end
