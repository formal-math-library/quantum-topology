/-
Drawings of webs restricted to parts of their nets.
-/
import Canon.Lemmas.Skein.SLnCounit.AgreesFigure
import Canon.Lemmas.Skein.SLnCounit.NetPart

/-!
# Restricted drawings

A drawing of a web restricted to a part of its net is a drawing of a web, an adapted choice
restricts to an adapted one, and the resolved drawing of the part is that of the whole, except
that the continuations of its end points lead to the slots of the part.

## Main results

* `Skein.SLnCounit.Net.Part.isGood_pullDrawing`,
  `Skein.SLnCounit.Net.Part.isAdapted_pullChoice`: restrictions.
* `Skein.SLnCounit.Net.Part.endPiece_pull`: the pieces at vertices agree.
-/

open Set RibbonGraphB

noncomputable section

namespace Skein.SLnCounit.Net.Part

variable {n : ℕ} [NeZero n] {N M : Net n} (ι : N.Part M) {D : Drawing M} {C : Choice M}

omit [NeZero n] in
/-- The ends of the edges go injectively. -/
theorem endEmb_injective :
    Function.Injective fun x : Fin N.edges × Bool => ((ι.edges x.1, x.2) : Fin M.edges × Bool) :=
  fun _ _ e => Prod.ext (ι.edges.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2

/-- The kinds of the vertices agree. -/
theorem kind_eq (c : Fin N.vertices) : M.kind (ι.vertices c) = N.kind c := by
  obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero ((N.card_legs c).trans_ne (NeZero.ne n))
  exact (M.side_eq _ _ ((ι.attach_inr_iff x c).2 hx)).symm.trans (N.side_eq x c hx)

omit [NeZero n] in
/-- **A shaped drawing restricts to a shaped drawing.** -/
theorem isShaped_pullDrawing (hD : D.IsShaped) : (ι.pullDrawing D).IsShaped where
  loop_contDiff i := hD.loop_contDiff _
  loopFraming_contDiff i := hD.loopFraming_contDiff _
  edge_contDiff j := hD.edge_contDiff _
  edgeFraming_contDiff j := hD.edgeFraming_contDiff _
  straight := hD.straight.imp fun _ h => ⟨h.1, fun x => h.2 (ι.edges x.1, x.2)⟩
  end_outward i := by
    have h := hD.end_outward (ι.ends i)
    rw [ι.freeEnd_eq] at h
    exact h
  placed :=
    { loop_periodic := fun i => hD.placed.loop_periodic (ι.loops i)
      loopVel_periodic := fun i => hD.placed.loopVel_periodic (ι.loops i)
      loopFraming_periodic := fun i => hD.placed.loopFraming_periodic (ι.loops i)
      joined := fun x y v hx hy => hD.placed.joined (ι.edges x.1, x.2) (ι.edges y.1, y.2)
        (ι.vertices v) ((ι.attach_inr_iff x v).2 hx) ((ι.attach_inr_iff y v).2 hy)
      end_level := fun i => by
        have h := hD.placed.end_level (ι.ends i)
        rw [ι.freeEnd_eq] at h
        exact h
      end_framing := fun i => by
        have h := hD.placed.end_framing (ι.ends i)
        rw [ι.freeEnd_eq] at h
        exact h
      loop_below := fun i => hD.placed.loop_below (ι.loops i)
      edge_below := fun j s hs hne => hD.placed.edge_below (ι.edges j) s hs fun e k he hk => by
        have h : M.attach (ι.edges j, e) = _ := ι.attach_eq (j, e)
        rw [hk] at h
        cases hx : N.attach (j, e) with
        | inl i => exact hne e i he hx
        | inr c => simp [hx] at h }

omit [NeZero n] in
/-- **A drawing of a web restricts to a drawing of a web.** -/
theorem isGood_pullDrawing (hD : D.IsGood) : (ι.pullDrawing D).IsGood where
  toIsShaped := ι.isShaped_pullDrawing hD.toIsShaped
  embedded :=
    { loop_mem := fun i => hD.embedded.loop_mem (ι.loops i)
      edge_mem := fun j => hD.embedded.edge_mem (ι.edges j)
      loop_independent := fun i => hD.embedded.loop_independent (ι.loops i)
      edge_independent := fun j => hD.embedded.edge_independent (ι.edges j)
      loop_injective := fun i i' s hs s' hs' he =>
        (hD.embedded.loop_injective _ _ s hs s' hs' he).imp_left fun e => ι.loops.injective e
      loop_edge := fun i j => hD.embedded.loop_edge (ι.loops i) (ι.edges j)
      edge_injective := fun j j' s hs s' hs' he => by
        rcases hD.embedded.edge_injective _ _ s hs s' hs' he with
          ⟨e1, e2⟩ | ⟨e, e', v, h1, h2, hv, hv'⟩
        · exact Or.inl ⟨ι.edges.injective e1, e2⟩
        · have h : M.attach (ι.edges j, e) = _ := ι.attach_eq (j, e)
          have h' : M.attach (ι.edges j', e') = _ := ι.attach_eq (j', e')
          rw [hv] at h
          rw [hv'] at h'
          cases hx : N.attach (j, e) with
          | inl i => simp [hx] at h
          | inr c =>
            cases hy : N.attach (j', e') with
            | inl i => simp [hy] at h'
            | inr c' =>
              simp only [hx, hy, Sum.map_inr, Sum.inr.injEq] at h h'
              obtain rfl := ι.vertices.injective (h.symm.trans h')
              exact Or.inr ⟨e, e', c, h1, h2, hx, hy⟩
      generic := fun x y v hx hy hxy => hD.embedded.generic (ι.edges x.1, x.2) (ι.edges y.1, y.2)
        (ι.vertices v) ((ι.attach_inr_iff x v).2 hx) ((ι.attach_inr_iff y v).2 hy)
        fun e => hxy (ι.endEmb_injective e)
      end_order := fun i k hik => by
        have h := hD.embedded.end_order (ι.ends.strictMono hik)
        simp only [ι.freeEnd_eq] at h
        exact h }

omit [NeZero n] in
/-- **An adapted choice restricts to an adapted choice.** -/
theorem isAdapted_pullChoice (hC : C.IsAdapted D) :
    (ι.pullChoice C).IsAdapted (ι.pullDrawing D) where
  up_pos _ := hC.up_pos _
  cross_ne_zero x c h := hC.cross_ne_zero (ι.edges x.1, x.2) _ ((ι.attach_inr_iff x c).2 h)
  speed_pos x c h := hC.speed_pos (ι.edges x.1, x.2) _ ((ι.attach_inr_iff x c).2 h)
  coord_eq x c h := hC.coord_eq (ι.edges x.1, x.2) _ ((ι.attach_inr_iff x c).2 h)
  window x y c hx hy hxy := hC.window (ι.edges x.1, x.2) (ι.edges y.1, y.2) _
    ((ι.attach_inr_iff x c).2 hx) ((ι.attach_inr_iff y c).2 hy)
    fun e => hxy (ι.endEmb_injective e)

omit [NeZero n] in
/-- The starting times agree. -/
theorem startTime_pull (x : Fin N.edges × Bool) :
    startTime (ι.pullDrawing D) x = startTime D (ι.edges x.1, x.2) := by
  unfold startTime
  rw [ι.attach_eq x]
  cases N.attach x <;> rfl

omit [NeZero n] in
/-- The parameters of the edges agree. -/
theorem edgeTime_pull (j : Fin N.edges) (σ : ℝ) :
    edgeTime (ι.pullDrawing D) j σ = edgeTime D (ι.edges j) σ := by
  simp only [edgeTime, ι.startTime_pull]

/-- The points and framings at the vertices agree. -/
theorem vertex_pull (hD : D.IsShaped) (c : Fin N.vertices) :
    vertexPos (ι.pullDrawing D) c = vertexPos D (ι.vertices c) ∧
      vertexFrame (ι.pullDrawing D) c = vertexFrame D (ι.vertices c) :=
  pos_eq_vertexPos hD.placed ((ι.attach_inr_iff _ c).2 (N.legEquiv c 0).2)

/-- The squares of the coupons agree. -/
theorem resolvedPlaque_pull (hD : D.IsShaped) (η : ℝ) (c : Fin N.vertices) :
    resolvedPlaque (ι.pullDrawing D) (ι.pullChoice C) η c =
      resolvedPlaque D C η (ι.vertices c) := by
  funext q
  rw [resolvedPlaque, resolvedPlaque, (ι.vertex_pull hD c).1, (ι.vertex_pull hD c).2]
  rfl

omit [NeZero n] in
/-- **The pieces at vertices agree.** -/
theorem endPiece_pull (hC : C.IsAdapted D) (η : ℝ) {x : Fin N.edges × Bool} {c : Fin N.vertices}
    (hx : N.attach x = .inr c) (u : ℝ) :
    endPiece (ι.pullDrawing D) (ι.pullChoice C) η x u =
      endPiece D C η (ι.edges x.1, x.2) u := by
  have hy : M.attach (ι.edges x.1, x.2) = .inr (ι.vertices c) := (ι.attach_inr_iff x c).2 hx
  have hs : C.slope (ι.vertices c) (ι.edges x.1, x.2) hy = (ι.pullChoice C).slope c x hx :=
    slope_eq_of_angle (ι.isAdapted_pullChoice hC) hC
      (fun z hz => ⟨(ι.edges z.1, z.2), (ι.attach_inr_iff z c).2 hz, rfl⟩) hx hy rfl
  rw [endPiece_of_inr _ _ η hx, endPiece_of_inr _ _ η hy, hs]
  rfl

omit [NeZero n] in
/-- The framings of the pieces at the ends agree. -/
theorem endPieceFraming_pull (x : Fin N.edges × Bool) (u : ℝ) :
    endPieceFraming (ι.pullDrawing D) x u = endPieceFraming D (ι.edges x.1, x.2) u := by
  cases h : N.attach x with
  | inl i =>
    rw [endPieceFraming_of_inl _ h, endPieceFraming_of_inl _ ((ι.attach_inl_iff x i).2 h)]
    rfl
  | inr c =>
    rw [endPieceFraming_of_inr _ h, endPieceFraming_of_inr _ ((ι.attach_inr_iff x c).2 h)]
    rfl

omit [NeZero n] in
/-- The resolved framings agree. -/
theorem resolvedFraming_pull (η : ℝ) (j : Fin N.edges) (s : ℝ) :
    resolvedFraming (ι.pullDrawing D) η j s = resolvedFraming D η (ι.edges j) s := by
  simp only [resolvedFraming, ι.endPieceFraming_pull]
  rfl

end Skein.SLnCounit.Net.Part

end
