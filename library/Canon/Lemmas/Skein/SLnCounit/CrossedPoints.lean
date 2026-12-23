/-
Two points of the colour of all strands that change places.
-/
import Canon.Lemmas.RibbonGraph.LaneBraid
import Canon.Lemmas.Skein.SLnCounit.ColouredPoints
import Canon.Lemmas.Skein.SLnCounit.WallEntries

/-!
# Crossed points

Two points with one direction that change their places along the centre line, the point that ends
higher passing in front, have the weights of the positive crossing of parallel strands as entries,
whatever the direction and the places.

## Main results

* `Skein.SLnCounit.entry_presentedVal_congr`: entries of diagrams with one figure.
* `Skein.SLnCounit.entry_presentedVal_crossLanes`: the standard crossing.
* `Skein.SLnCounit.entry_presentedVal_crossedPoints`: two points that change places.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}

/-- Diagrams with the same figure between boundaries with the same points have the same
entries. -/
theorem entry_presentedVal_congr {X Y X' Y' : Boundary (VectorCat R n v)} (hX : X.IsCentred)
    (hY : Y.IsCentred) (hX' : X'.IsCentred) (hY' : Y'.IsCentred) (eX : X.pts = X'.pts)
    (eY : Y.pts = Y'.pts) (D : Diagram X Y) (D' : Diagram X' Y') (h : D.figure = D'.figure)
    (a b : List (Fin n)) :
    entry (D.presentedVal (VectorCat.isRibbon_twist v) hX hY) a b =
      entry (D'.presentedVal (VectorCat.isRibbon_twist v) hX' hY') a b := by
  obtain rfl := Boundary.eq_of_pts_eq eX
  obtain rfl := Boundary.eq_of_pts_eq eY
  rw [Diagram.presentedVal_eq_of_figure_eq (VectorCat.isRibbon_twist v) hX hY h]

/-- A row with one direction may be read from either side. -/
theorem pts_endRow_rev {m : ℕ} {b : Bool} {q : Fin m → ℝ} {hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1}
    {hmono : StrictMono q} (L : Lanes m) {t : ℝ}
    (h : ∀ i, L.pos i t = (1 / 2, q (Fin.rev i))) :
    (endRow (R := R) (n := n) v (fun _ => b) q hq hmono).pts =
      ((L.tracks (fun _ => colour v) fun _ => b).boundary t).pts := by
  refine (Fin.rev_surjective.range_comp fun i =>
    (((1 : ℝ) / 2, q i), ((1 : ℝ), (0 : ℝ)), colour (R := R) (n := n) v, b)).symm.trans
    (congrArg range (funext fun i => ?_))
  simp [h, Lanes.tracks]

/-- The standard crossing has the weights of the positive crossing as entries. -/
theorem entry_presentedVal_crossLanes (b : Bool) (a c i j : Fin n) :
    entry ((Lanes.crossLanes.tracks (fun _ => colour (R := R) (n := n) v)
          fun _ => b).diagram.presentedVal
        (VectorCat.isRibbon_twist v) (Lanes.crossLanes.isCentred_tracks_zero _ _)
        (Lanes.crossLanes.isCentred_tracks_one _ _))
      [a, c] [i, j] = rPos v a c i j := by
  let P : Boundary (VectorCat R n v) := Boundary.point (1 / 2, 1 / 2)
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ (colour v) b
  have hP : P.pts = {((1 / 2, 1 / 2), (1, 0), colour v, b)} := rfl
  have hPc : P.IsCentred := Boundary.isCentred_of_pts_eq_singleton hP
  have hend : ∀ (t : ℝ) (e : Fin 2 ≃ Fin 2), (∀ i, Lanes.crossLanes.pos (e i) t =
      ((1 : ℝ) / 2, ![1 / 4, 3 / 4] i)) →
      ((Lanes.crossLanes.tracks (fun _ => colour (R := R) (n := n) v) fun _ => b).boundary t).pts =
        (P.tensor P).pts := by
    intro t e he
    refine (e.surjective.range_comp fun i => (Lanes.crossLanes.pos i t, ((1 : ℝ), (0 : ℝ)),
      colour (R := R) (n := n) v, b)).symm.trans ?_
    simp only [Function.comp_def, he]
    ext z
    simp only [Boundary.tensor, hP, image_singleton, mem_union, mem_singleton_iff, mem_range,
      Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect,
      Fin.exists_fin_two]
    norm_num [eq_comm]
  have h0 := hend 0 (Equiv.refl _) fun i => by
    simp only [Lanes.crossLanes, braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num)]
    fin_cases i <;> norm_num
  have h1 := hend 1 (Equiv.swap 0 1) fun i => by
    simp only [Lanes.crossLanes, braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num)]
    fin_cases i <;> norm_num
  have hc : ∀ f : Fin 2 → VectorCat R n v, (∀ i, f i = colour v) →
      f = ![colour v, colour v] := fun f h => funext fun i => by fin_cases i <;> simp [h]
  have hd : ∀ f : Fin 2 → Bool, (∀ i, f i = b) → f = ![b, b] := fun f h => funext fun i => by
    fin_cases i <;> simp [h]
  have hfig : (Lanes.crossLanes.tracks (fun _ => colour (R := R) (n := n) v) fun _ => b).figure =
      (Lanes.crossLanes.tracks ![colour v, colour v] ![b, b]).figure := by
    rw [← hc (fun _ => colour v) fun _ => rfl, ← hd (fun _ => b) fun _ => rfl]
  obtain ⟨E, hE⟩ := (Lanes.crossLanes.tracks
    (fun _ => colour (R := R) (n := n) v) fun _ => b).exists_diagram (P.tensor P) (P.tensor P)
      h0.symm h1.symm
  rw [entry_presentedVal_congr _ _ (hPc.tensor hPc) (hPc.tensor hPc) h0 h1 _ E
      ((MovingPoints.figure_diagram _).trans hE.symm),
    Lanes.presentedVal_crossLanes (VectorCat.isRibbon_twist v) hP hP _ _ E (hE.trans hfig),
    (Preserves.inv (Preserves.evalObjTensor P P)).entry_comp_left,
    (Preserves.evalObjTensor P P).entry_comp_right]
  have key : ∀ {Q : VectorCat R n v}, Q = ⟨.gen !b⟩ →
      entry (β_ Q Q).hom [a, c] [i, j] = rPos v a c i j := by
    rintro _ rfl
    exact entry_braiding_same (!b) a c i j
  refine key ((Boundary.evalObj_of_pts_eq_singleton' hP).trans ?_)
  cases b <;> rfl

/-- **Two points that change places**, the one that ends higher in front, have the weights of the
positive crossing of parallel strands as entries. -/
theorem entry_presentedVal_crossedPoints (L : Lanes 2) (b : Bool) {q q' : Fin 2 → ℝ}
    {hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1} {hmono : StrictMono q}
    {hq' : ∀ i, q' i ∈ Ioo (0 : ℝ) 1} {hmono' : StrictMono q'}
    (h0 : ∀ i, L.pos i 0 = (1 / 2, q i)) (h1 : ∀ i, L.pos i 1 = (1 / 2, q' (Fin.rev i)))
    (hover : ∀ t, (L.pos 0 t).2 = (L.pos 1 t).2 → (L.pos 1 t).1 < (L.pos 0 t).1)
    {D : Diagram (endRow (R := R) (n := n) v (fun _ => b) q hq hmono)
      (endRow v (fun _ => b) q' hq' hmono')}
    (hD : D.figure = (colouredPoints v L fun _ => b).figure) (a c i j : Fin n) :
    entry (D.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow isCentred_endRow)
      [a, c] [i, j] = rPos v a c i j := by
  have hθ := VectorCat.isRibbon_twist (R := R) (n := n) v
  let col : Fin 2 → VectorCat R n v := fun _ => colour v
  let dir : Fin 2 → Bool := fun _ => b
  let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1 := fun i => by fin_cases i <;> norm_num [p]
  have hpm : StrictMono p := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | norm_num [p]
  -- from the places of the row to those of the standard crossing, and back
  let L₁ := Lanes.slide q p hq hp hmono.injective fun i j h => hpm (hmono.lt_iff_lt.1 h)
  let L₂ := Lanes.slide (fun i => p i.rev) (fun i => q' i.rev) (fun i => hp _) (fun i => hq' _)
    (hpm.injective.comp Fin.rev_injective) fun i j h => hmono' (hpm.lt_iff_lt.1 h)
  have hC0 : ∀ i, Lanes.crossLanes.pos i 0 = (1 / 2, p i) := fun i => by
    simp only [Lanes.crossLanes, braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num), p]
    fin_cases i <;> norm_num [Fin.rev]
  have hC1 : ∀ i, Lanes.crossLanes.pos i 1 = (1 / 2, p i.rev) := fun i => by
    simp only [Lanes.crossLanes, braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num), p]
    fin_cases i <;> norm_num [Fin.rev]
  have e₂ : ∀ i, Lanes.crossLanes.pos i 1 = L₂.pos i 0 := fun i => by
    rw [hC1, Lanes.slide_pos_zero]
  have e₁ : ∀ i, L₁.pos i 1 = (Lanes.crossLanes.concat L₂ e₂).pos i 0 := fun i => by
    rw [Lanes.slide_pos_one, Lanes.concat_pos_zero, hC0]
  let M := L₁.concat (Lanes.crossLanes.concat L₂ e₂) e₁
  -- the ends and the order of the depths
  have hM0 : ∀ i, M.pos i 0 = L.pos i 0 := fun i => by
    rw [Lanes.concat_pos_zero, Lanes.slide_pos_zero, h0]
  have hM1 : ∀ i, M.pos i 1 = L.pos i 1 := fun i => by
    rw [Lanes.concat_pos_one, Lanes.concat_pos_one, Lanes.slide_pos_one, h1]
  have hrank : Function.Injective ![(1 : ℝ), 0] := fun i j e => by
    revert e; fin_cases i <;> fin_cases j <;> norm_num
  have hL : L.Layered ![1, 0] := fun t i j hy hr => by
    revert hy hr
    fin_cases i <;> fin_cases j <;> intro hy hr <;>
      simp only [Fin.zero_eta, Fin.mk_one] at hy hr ⊢ <;> norm_num at hr
    exact hover t hy.symm
  have hM : M.Layered ![1, 0] := (Lanes.layered_slide _ _ _ _ _).concat
    ((Lanes.layered_crossLanes (by norm_num)).concat (Lanes.layered_slide _ _ _ _ _) e₂) e₁
  have hb : ∀ (N : Lanes 2) (t : ℝ) {r : Fin 2 → ℝ} {hr : ∀ i, r i ∈ Ioo (0 : ℝ) 1}
      {hrm : StrictMono r}, (∀ i, N.pos i t = (1 / 2, r i)) →
      (endRow (R := R) (n := n) v dir r hr hrm).pts = ((N.tracks col dir).boundary t).pts :=
    fun N t _ _ _ h => boundary_colouredPoints v N dir h
  have hX := hb L 0 (hr := hq) (hrm := hmono) h0
  have hY := pts_endRow_rev (R := R) (n := n) (v := v) (b := b) (hq := hq') (hmono := hmono') L h1
  have hX' : (endRow (R := R) (n := n) v dir q hq hmono).pts =
      ((M.tracks col dir).boundary 0).pts :=
    hb M 0 fun i => (hM0 i).trans (h0 i)
  have hY' : (endRow (R := R) (n := n) v dir q' hq' hmono').pts =
      ((M.tracks col dir).boundary 1).pts :=
    pts_endRow_rev M fun i => (hM1 i).trans (h1 i)
  obtain ⟨D', hD'⟩ := (M.tracks col dir).exists_diagram _ _ hX' hY'
  rw [Lanes.presentedVal_eq_of_same_ends hθ col dir L M hrank hL hM (fun i => (hM0 i).symm)
      (fun i => (hM1 i).symm) isCentred_endRow isCentred_endRow hX hY hD hD',
    entry_presentedVal_congr isCentred_endRow isCentred_endRow (M.isCentred_tracks_zero col dir)
      (M.isCentred_tracks_one col dir) hX' hY' D' (M.tracks col dir).diagram
      (hD'.trans (MovingPoints.figure_diagram _).symm),
    Lanes.presentedVal_concat hθ col dir, Lanes.presentedVal_concat hθ col dir]
  have hs₁ : ((L₁.tracks col dir).boundary 0).pointList.map Boundary.ptObj =
      ((L₁.tracks col dir).boundary 1).pointList.map Boundary.ptObj := by
    rw [← Boundary.eq_of_pts_eq (hb L₁ 0 (hr := hq) (hrm := hmono)
        fun i => Lanes.slide_pos_zero _ _ _ _ i),
      ← Boundary.eq_of_pts_eq (hb L₁ 1 (hr := hp) (hrm := hpm)
        fun i => Lanes.slide_pos_one _ _ _ _ i)]
    exact evalObj_endRow
  have hs₂ : ((L₂.tracks col dir).boundary 0).pointList.map Boundary.ptObj =
      ((L₂.tracks col dir).boundary 1).pointList.map Boundary.ptObj := by
    rw [← Boundary.eq_of_pts_eq (pts_endRow_rev (R := R) (n := n) (v := v) (b := b) (hq := hp)
        (hmono := hpm) L₂ fun i => Lanes.slide_pos_zero _ _ _ _ i),
      ← Boundary.eq_of_pts_eq (pts_endRow_rev (R := R) (n := n) (v := v) (b := b) (hq := hq')
        (hmono := hmono') L₂ fun i => Lanes.slide_pos_one _ _ _ _ i)]
    exact evalObj_endRow
  rw [Lanes.presentedVal_slide hθ col dir _ _ _ _ hs₁,
    Lanes.presentedVal_slide hθ col dir _ _ _ _ hs₂]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [(Preserves.eqToHom _).entry_comp_left, (Preserves.eqToHom _).entry_comp_right]
  exact entry_presentedVal_crossLanes b a c i j

end Skein.SLnCounit

end
