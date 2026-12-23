/-
The diagram of a sink next to a source in the bent cube.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.Skein.SLnCounit.InteriorSinkSourceLegs
import Canon.RibbonGraph.EmptyBoundary

/-!
# A sink next to a source in the bent cube

In the bent cube the squashed and twisted picture of a sink next to a source, with its vertices
replaced by small coupons, consists of two coupons side by side with descending legs: on the
right those of the source, on the left their mirror image. So its value has as entries the
products of the weights of two vertices.

## Main definitions

* `Skein.SLnCounit.mirrorCurves`: the mirror image of descending legs.
* `Skein.SLnCounit.pairSquare`: the squares of the coupons of the two vertices.

## Main results

* `Skein.SLnCounit.exists_sinkSource_diagram`: the diagram and its entries.
-/

open CategoryTheory MonoidalCategory Set Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-! ### Symmetry -/

/-- A side is odd. -/
theorem bendSide_neg {w : ℝ} (hw : 0 < w) (b : ℝ) : bendSide w (-b) = -bendSide w b := by
  have h : ∀ x : ℝ, smoothTransition (1 - x) = 1 - smoothTransition x := fun x => by
    have hd := smoothTransition.pos_denom x
    rw [smoothTransition, smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
      add_comm (expNegInvGlue (1 - x)), ← add_div, add_comm (expNegInvGlue (1 - x)),
      div_self hd.ne']
  simp only [bendSide, smoothStep]
  rw [show (-b - -w) / (w - -w) = 1 - (b - -w) / (w - -w) by field_simp; ring, h]
  ring

/-- The flat drop is even. -/
theorem flatDrop_neg (b : ℝ) : flatDrop (-b) = flatDrop b := by
  rw [flatDrop, flatDrop, bendSide_neg (by norm_num), neg_neg]
  ring

/-- The factor of the squashing is even. -/
theorem stretch_neg (n : ℕ) (b : ℝ) : stretch n (-b) = stretch n b := by
  simp only [stretch, neg_neg]
  ring

/-- A twist of a mirrored point. -/
theorem twistAt_neg_fst (c a x t : ℝ) :
    twistAt c a (-x, t) = (-(twistAt (-c) (-a) (x, t)).1, (twistAt (-c) (-a) (x, t)).2) := by
  simp only [twistAt, twistAngle, neg_mul, cos_neg, sin_neg,
    show (-x - c) ^ 2 = (x - -c) ^ 2 by ring]
  exact Prod.ext (by ring) (by ring)

/-- The twists commute with the mirror. -/
theorem twistPlane_neg_fst (s : ℝ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    twistPlane s (-x, t) = (-(twistPlane s (x, t)).1, (twistPlane s (x, t)).2) := by
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have hc : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
  have h1 : twistAt (-1 / 2) (s * (π / 2)) (x, t) = (x, t) := twistAt_of_ge (by
    show squashScale ≤ (x - -1 / 2) ^ 2 + t ^ 2
    nlinarith [sq_nonneg t])
  set p := twistAt (1 / 2) (-(s * (π / 2))) (x, t) with hp
  have h2 : twistAt (-1 / 2) (s * (π / 2)) p = p := by
    refine twistAt_of_ge ?_
    rcases le_or_gt squashScale ((x - 1 / 2) ^ 2 + t ^ 2) with h | h
    · rw [hp, twistAt_of_ge (p := (x, t)) h]
      show squashScale ≤ (x - -1 / 2) ^ 2 + t ^ 2
      nlinarith [sq_nonneg t]
    · have hd := sq_dist_twistAt (1 / 2) (-(s * (π / 2))) (x, t)
      rw [← hp] at hd
      have h' : 2 / 5 ≤ p.1 := by nlinarith [sq_nonneg p.2, sq_nonneg (p.1 - 2 / 5)]
      nlinarith [sq_nonneg p.2]
  rw [twistPlane, twistPlane, h1, twistAt_neg_fst, hc, twistAt_neg_fst, neg_neg, ← hp,
    show -(1 / 2 : ℝ) = -1 / 2 by norm_num, h2]

/-- The horseshoe commutes with the mirror. -/
theorem bend_neg_fst (s : ℝ) (q : ℝ × ℝ) :
    bend flatProfile s (-q.1, q.2) =
      (-(bend flatProfile s q).1, (bend flatProfile s q).2) := by
  simp only [bend, flatProfile, bendSide_neg one_pos, flatDrop_neg]
  exact Prod.ext (by ring) rfl

/-- The square of the coupon of a vertex at the size `ε`, in the plane. -/
def pairSquare (right : Bool) (ε : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((pairCentre right).1 + ε * (q.1 - 1 / 2), ε * (q.2 - 2))

/-! ### Mirror images of descending legs -/

variable {n : ℕ} {k : Bool}

/-- The mirror image of descending legs, numbered from the other side. -/
def mirrorCurves (P : PlanarCurves (descGraph n k)) (k' : Bool) :
    PlanarCurves (descGraph n k') where
  curve j s := (1 - (P.curve j.rev s).1, (P.curve j.rev s).2)
  across _ q := 1 - P.across (0 : Fin 1) (1 - q.1, q.2)
  low _ := P.low (0 : Fin 1)
  high _ := P.high (0 : Fin 1)

/-- Mirror images of descending legs descend. -/
theorem IsDescending.mirror {P : PlanarCurves (descGraph n k)} {y : Fin n → ℝ}
    (h : IsDescending P y) (k' : Bool) :
    IsDescending (mirrorCurves P k') fun j => 1 - y j.rev where
  contDiff j := (contDiff_const.sub (h.contDiff j.rev).fst).prodMk (h.contDiff j.rev).snd
  rises j s hs := by
    have hd : HasDerivAt ((mirrorCurves P k').curve j)
        (-(deriv (P.curve j.rev) s).1, (deriv (P.curve j.rev) s).2) s := by
      have h0 := ((h.contDiff j.rev).differentiable (by simp) s).hasDerivAt
      have h1 : HasDerivAt (fun s => (P.curve j.rev s).1) (deriv (P.curve j.rev) s).1 s := h0.fst
      have h2 : HasDerivAt (fun s => (P.curve j.rev s).2) (deriv (P.curve j.rev) s).2 s := h0.snd
      exact (h1.const_sub 1).prodMk h2
    rw [hd.deriv]
    exact h.rises j.rev s hs
  start j := by simp [mirrorCurves, h.start]
  vertical j := (h.vertical j.rev).mono fun s hs => by simp [mirrorCurves, hs]
  height j := h.height j.rev
  below j := by
    obtain ⟨h1, h2⟩ := h.below j.rev
    constructor <;> simp only [mirrorCurves, sub_zero, sub_self] <;> linarith
  ordered j l hjl s hs s' hs' e := by
    have := h.ordered l.rev j.rev (Fin.rev_lt_rev.2 hjl) s' hs' s hs e.symm
    show 1 - (P.curve j.rev s).1 < 1 - (P.curve l.rev s').1
    linarith
  inside j s hs := by
    obtain ⟨h1, h2⟩ := h.inside j.rev s hs
    exact ⟨by show 0 < 1 - _; linarith, by show 1 - _ < 1; linarith⟩
  contDiff_across := contDiff_const.sub (h.contDiff_across.comp
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
  across_increases q hq := by
    have hq' : ((1 - q.1, q.2) : ℝ × ℝ) ∈ unitSquare :=
      ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
    have hsm : ContDiff ℝ ∞ ((mirrorCurves P k').across 0) := contDiff_const.sub
      (h.contDiff_across.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
    have h1 : HasDerivAt (fun x => (mirrorCurves P k').across 0 (x, q.2))
        (fderiv ℝ ((mirrorCurves P k').across 0) q (1, 0)) q.1 :=
      (hsm.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    have h2 : HasDerivAt (fun x => (mirrorCurves P k').across 0 (x, q.2))
        (-(fderiv ℝ (P.across 0) (1 - q.1, q.2) (-1, 0))) q.1 :=
      ((h.contDiff_across.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt q.1
        (((hasDerivAt_id q.1).const_sub 1).prodMk (hasDerivAt_const q.1 q.2))).const_sub 1
    rw [h1.unique h2, show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp, map_neg, neg_neg]
    exact h.across_increases _ hq'
  across_mem q hq := by
    obtain ⟨h1, h2⟩ := h.across_mem (1 - q.1, q.2)
      ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
    exact ⟨by show 0 < 1 - _; linarith, by show 1 - _ < 1; linarith⟩
  low_pos := h.low_pos
  high_pos := h.high_pos
  top_lt := h.top_lt

/-! ### The picture in the cube -/

variable (n)

/-- An edge in the cube between the bottom and the square, in the direction of the edge. -/
theorem contDiff_horseCoord_pairPath (ε : ℝ) (right : Bool) (i : Fin n) :
    ContDiff ℝ ∞ fun s =>
      horseCoord flatProfile 0 0 (pairPath n right i (pairTime n right i ε s)) := by
  have hfan : ContDiff ℝ ∞ WebPicture.fan :=
    contDiff_const.sub ((contDiff_const.sub contDiff_id).mul
      ((smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id)))
  have hb : ContDiff ℝ ∞ (pairTime n right i ε) := by
    cases right <;> unfold pairTime <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      fun_prop
  have hu : ContDiff ℝ ∞ fun b : ℝ => if right then b - 1 / 2 else -1 / 2 - b := by
    cases right <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hq := (contDiff_twistPlane (contDiff_const (c := (1 : ℝ)))
    (contDiff_id.prodMk ((contDiff_stretch n).mul (contDiff_const.mul (hfan.comp hu)
      (f := fun _ => WebPicture.strandPos n i))))).comp hb
  exact contDiff_const.prodMk (((contDiff_const.mul ((contDiff_const.add (hq.snd.div_const 4)).mul
    (flatProfile.contDiff_side.comp hq.fst))).add contDiff_const).prodMk
      ((((contDiff_const.mul hq.snd).sub (flatProfile.contDiff_drop.comp hq.fst)).add
        contDiff_const).div_const 3))

/-- An edge on the left is the mirror of a leg of the source. -/
theorem pairPath_false (i : Fin n) {u : ℝ} (hu : 0 ≤ u) :
    pairPath n false i (-(1 / 2 + u)) = (-(legPoint n i u).1, (legPoint n i u).2) := by
  simp only [pairPath, legPoint, Bool.false_eq_true, if_false, if_true, stretch_neg,
    show -1 / 2 - -(1 / 2 + u) = u by ring, add_sub_cancel_left]
  exact twistPlane_neg_fst 1 (by linarith) _

/-! ### The diagram -/

variable {n} {R : Type u} [CommRing R] (v : Rˣ)

/-- The figure of descending legs, ribbon by ribbon. -/
theorem figure_descending {P : PlanarCurves (descGraph n k)}
    {A B : Boundary (VectorCat R n v)} {D : Diagram A B}
    (hD : D.shape = P.shape (descColouring n k v)) :
    D.figure.1 = (⋃ i, (curveFigure (fun s => ((1 : ℝ) / 2, P.curve i s)) (fun _ => (1, 0, 0))
      (outward k) (colour (R := R) (n := n) v)).1) ∧
      D.figure.2 = {(unitSquare.domRestrict fun q => ((1 : ℝ) / 2, P.square (0 : Fin 1) q),
        Arrow.mk ((listPowIso n v (!k) n).hom ≫ vertexColour (R := R) v (!k)))} := by
  rw [← D.ofShape_eq _ hD]
  refine ⟨Set.ext fun z => ?_, ?_⟩
  · rw [mem_iUnion]
    rfl
  · have : Nonempty (Fin 1) := ⟨0⟩
    refine (congrArg range (funext fun c => ?_)).trans (range_const (ι := Fin 1))
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact Prod.ext rfl (arrow_mk_eqToHom_comp _ _)

/-- A figure with given parts, moved by a half. -/
theorem map_half_fst {ι : Type*} (h : Block) (hh : h.lin (1, 0) = (1, 0))
    {F : Figure (VectorCat R n v)}
    {γ : ι → ℝ → ℝ × ℝ × ℝ} (hγ : ∀ i, Differentiable ℝ (γ i)) {σ : ℝ}
    (hF : F.1 = ⋃ i, (curveFigure (γ i) (fun _ => (1, 0, 0)) σ (colour (R := R) v)).1) :
    (F.map (Block.tube fun _ => h)).1 = ⋃ i, (curveFigure (Block.tube (fun _ => h) ∘ γ i)
      (fun _ => (1, 0, 0)) σ (colour (R := R) v)).1 := by
  show _ '' F.1 = _
  rw [hF, image_iUnion]
  refine iUnion_congr fun i => ?_
  refine (congrArg Prod.fst (curveFigureOn_map_tube_const h (hγ i) (Icc 0 1)
    (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ (colour (R := R) (n := n) v))).trans ?_
  simp only [hh]
  rfl

/-- The legs on the left, in the cube. -/
theorem tube_lHalf_mirror (ε : ℝ) (hε : 0 < ε) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Block.tube (fun _ => Block.lHalf)
        (1 / 2, (mirrorCurves (sourceLegs n ε) true).curve i.rev s) =
      horseCoord flatProfile 0 0 (pairPath n false i (pairTime n false i ε s)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_farPos_le n i)
  have hu : 0 ≤ sourceLegTime n ε i s := by
    rw [sourceLegTime]
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (show 0 ≤ 2 + farPos n i by linarith),
      mul_nonneg hs.1 hε.le]
  rw [show pairTime n false i ε s = -(1 / 2 + sourceLegTime n ε i s) by
      simp [pairTime, sourceLegTime]; ring,
    pairPath_false n i hu]
  simp only [mirrorCurves, sourceLegs, Fin.rev_rev, legHeight, horseCoord, bend_neg_fst,
    Block.tube, Block.lHalf, Block.app_rect]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- The legs on the right, in the cube. -/
theorem tube_rHalf_sourceLegs (ε : ℝ) (hε : 0 < ε) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Block.tube (fun _ => Block.rHalf) (1 / 2, (sourceLegs n ε).curve i (1 - s)) =
      horseCoord flatProfile 0 0 (pairPath n true i (pairTime n true i ε s)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_farPos_le n i)
  have hu : 0 ≤ sourceLegTime n ε i (1 - s) := by
    rw [sourceLegTime]
    nlinarith [mul_nonneg hs.1 (show 0 ≤ 2 + farPos n i by linarith),
      mul_nonneg (sub_nonneg.2 hs.2) hε.le]
  rw [show pairTime n true i ε s = 1 / 2 + sourceLegTime n ε i (1 - s) by
      simp [pairTime, sourceLegTime]; ring,
    show pairPath n true i (1 / 2 + sourceLegTime n ε i (1 - s)) =
      legPoint n i (sourceLegTime n ε i (1 - s)) from rfl]
  simp only [sourceLegs, legHeight, horseCoord, Block.tube, Block.rHalf, Block.app_rect]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- **The sink next to the source in the bent cube**: a diagram with the edges and squares of the
picture, whose entries are the products of the weights of the two vertices, the states read in
the order of increasing second coordinate. -/
theorem exists_sinkSource_diagram (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ^ 2 ≤ flatScale) :
    ∃ E : Diagram (horseBoundary n v) (∅ : Boundary (VectorCat R n v)),
      E.strandFigure = ⋃ right, ⋃ i, (curveFigure
        (fun s => horseCoord flatProfile 0 0 (pairPath n right i (pairTime n right i ε s)))
        (fun _ => (1, 0, 0)) 1 (colour (R := R) (n := n) v)).1 ∧
      E.couponFigure = range (fun right : Bool =>
        (unitSquare.domRestrict fun q => horseCoord flatProfile 0 0 (pairSquare right ε q),
          Arrow.mk ((listPowIso n v right n).hom ≫ vertexColour (R := R) v right))) ∧
      ∀ g h : Fin n → Fin n,
        entry (E.presentedVal (VectorCat.isRibbon_twist v) (isCentred_horseBoundary n v)
          (fun _ ha => ha.elim)) (List.ofFn g ++ List.ofFn h) [] =
          vertexOut v g * vertexOut v h := by
  have hε1 : ε < 1 / 10 := by
    have hfs : flatScale < twistScale / 16 :=
      scaleBelow_lt (div_pos twistScale_pos (by norm_num))
    nlinarith [twistScale_div_lt]
  set yR : Fin n → ℝ := fun i => 8 / 9 * (1 + farPos n i / 4) with hyR
  set yL : Fin n → ℝ := fun j => 1 - yR j.rev with hyL
  have hR : IsDescending (sourceLegs n ε) yR := isDescending_sourceLegs n hn hε hε'
  have hL : IsDescending (mirrorCurves (sourceLegs n ε) true) yL := hR.mirror true
  set LR := Lanes.slide yR yR hR.start_mem hR.start_mem hR.strictMono_start.injective
    fun _ _ h => h
  set LL := Lanes.slide yL yL hL.start_mem hL.start_mem hL.strictMono_start.injective
    fun _ _ h => h
  set AR := (strandTracks (R := R) (n := n) v LR fun _ => true).boundary 0
  set AL := (strandTracks (R := R) (n := n) v LL fun _ => false).boundary 0 with hALdef
  have hAR : AR.pts = range fun j => (((1 : ℝ) / 2, yR j), ((1 : ℝ), (0 : ℝ)), colour v, false) :=
    congrArg range (funext fun j => by
      show (LR.pos j 0, ((1 : ℝ), (0 : ℝ)), colour v, !true) = _
      rw [Lanes.slide_pos_zero]
      rfl)
  have hAL : AL.pts = range fun j => (((1 : ℝ) / 2, yL j), ((1 : ℝ), (0 : ℝ)), colour v, true) :=
    congrArg range (funext fun j => by
      show (LL.pos j 0, ((1 : ℝ), (0 : ℝ)), colour v, !false) = _
      rw [Lanes.slide_pos_zero]
      rfl)
  have h0 : (∅ : Boundary (VectorCat R n v)).pts = ∅ := rfl
  have hc0 : (∅ : Boundary (VectorCat R n v)).IsCentred := fun _ ha => ha.elim
  obtain ⟨DR, hDR⟩ := hR.exists_diagram hAR h0
  obtain ⟨DL, hDL⟩ := hL.exists_diagram hAL h0
  have hX : horseBoundary n v = AL.tensor AR := by
    refine Boundary.eq_of_pts_eq ?_
    show _ ∪ _ = Boundary.movePt Block.lHalf '' AL.pts ∪ Boundary.movePt Block.rHalf '' AR.pts
    rw [hAL, hAR, ← range_comp, ← range_comp]
    refine congrArg₂ _ ?_ ?_
    · rw [← Fin.rev_involutive.surjective.range_comp fun i : Fin n =>
        (((1 : ℝ) / 2, horsePlace n false i), ((1 : ℝ), (0 : ℝ)), colour (R := R) v, true)]
      refine congrArg range (funext fun i => ?_)
      simp only [Function.comp_apply, Boundary.movePt, Block.lHalf, Block.app_rect,
        Block.lin_rect, horsePlace, hyL, hyR]
      norm_num
      ring
    · refine congrArg range (funext fun i => ?_)
      simp only [Function.comp_apply, Boundary.movePt, Block.rHalf, Block.app_rect,
        Block.lin_rect, horsePlace, hyR]
      norm_num
      ring
  have hY : (∅ : Boundary (VectorCat R n v)) =
      (∅ : Boundary (VectorCat R n v)).tensor ∅ := Boundary.eq_of_pts_eq (by
    show _ = _ '' (∅ : Boundary (VectorCat R n v)).pts ∪ _
    simp [h0])
  suffices main : ∀ {X Y : Boundary (VectorCat R n v)}, X = AL.tensor AR →
      Y = (∅ : Boundary (VectorCat R n v)).tensor ∅ → ∀ (hX' : X.IsCentred) (hY' : Y.IsCentred),
      ∃ E : Diagram X Y, E.strandFigure = ⋃ right, ⋃ i, (curveFigure
        (fun s => horseCoord flatProfile 0 0 (pairPath n right i (pairTime n right i ε s)))
        (fun _ => (1, 0, 0)) 1 (colour (R := R) (n := n) v)).1 ∧
      E.couponFigure = range (fun right : Bool =>
        (unitSquare.domRestrict fun q => horseCoord flatProfile 0 0 (pairSquare right ε q),
          Arrow.mk ((listPowIso n v right n).hom ≫ vertexColour (R := R) v right))) ∧
      ∀ g h : Fin n → Fin n,
        entry (E.presentedVal (VectorCat.isRibbon_twist v) hX' hY') (List.ofFn g ++ List.ofFn h)
          [] = vertexOut v g * vertexOut v h from
    main hX hY _ _
  rintro X Y rfl rfl hX' hY'
  have hsq : ∀ m ∈ ({Block.lHalf, Block.rHalf} : Set Block), 0 < m.det ∧
      ∀ p ∈ openSquare, m.app p ∈ openSquare := by
    rintro m (rfl | rfl) <;> refine ⟨by simp [Block.lHalf, Block.rHalf, Block.det, Block.rect],
      fun p hp => ?_⟩ <;>
    · simp only [openSquare, mem_prod, mem_Ioo, Block.lHalf, Block.rHalf, Block.app_rect] at hp ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨H, hH⟩ := exists_diagram_juxtapose DL DR (hsq _ (Or.inl rfl)).1 (hsq _ (Or.inl rfl)).2
    (hsq _ (Or.inr rfl)).1 (hsq _ (Or.inr rfl)).2 (fun p hp q hq e => by
      simp only [openSquare, mem_prod, mem_Ioo] at hp hq
      simp only [Block.lHalf, Block.rHalf, Block.app_rect, Prod.mk.injEq] at e
      linarith)
    (X := AL.tensor AR) (Y := (∅ : Boundary (VectorCat R n v)).tensor ∅) rfl rfl
  refine ⟨H, ?_, ?_, fun g h => ?_⟩
  · show H.figure.1 = _
    rw [← iSup_eq_iUnion, iSup_bool_eq, sup_comm, hH]
    show (DL.figure.map _).1 ∪ (DR.figure.map _).1 = _
    rw [map_half_fst v Block.lHalf (by simp [Block.lHalf, Block.lin_rect])
        (fun i => (contDiff_const.prodMk (hL.contDiff i)).differentiable (by simp))
        (figure_descending v hDL).1,
      map_half_fst v Block.rHalf (by simp [Block.rHalf, Block.lin_rect])
        (fun i => (contDiff_const.prodMk (hR.contDiff i)).differentiable (by simp))
        (figure_descending v hDR).1]
    have hds : ∀ right i, Differentiable ℝ fun s =>
        horseCoord flatProfile 0 0 (pairPath n right i (pairTime n right i ε s)) := fun right i =>
      (contDiff_horseCoord_pairPath n ε right i).differentiable (by simp)
    refine congrArg₂ _ ?_ ?_
    · rw [← Fin.rev_involutive.surjective.iUnion_comp]
      refine iUnion_congr fun i => congrArg Prod.fst ?_
      exact curveFigureOn_congr zero_lt_one
        (((Block.contDiff_tube_const _).comp (contDiff_const.prodMk (hL.contDiff i.rev))
          ).differentiable (by simp)) (hds false i)
        (fun s hs => tube_lHalf_mirror ε hε i hs) (fun _ _ => rfl) 1 _
    · refine iUnion_congr fun i => congrArg Prod.fst ?_
      have e := curveFigure_comp_affine_rev (zero_lt_one' ℝ)
        (Block.tube (fun _ => Block.rHalf) ∘ fun s => ((1 : ℝ) / 2, (sourceLegs n ε).curve i s))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) 1 (colour (R := R) (n := n) v)
      refine e.symm.trans ?_
      simp only [sub_zero, one_mul, Function.comp_apply]
      exact curveFigureOn_congr zero_lt_one
        (((Block.contDiff_tube_const _).comp (contDiff_const.prodMk ((hR.contDiff i).comp
          (contDiff_const.sub contDiff_id)))).differentiable (by simp)) (hds true i)
        (fun s hs => tube_rHalf_sourceLegs ε hε i hs) (fun _ _ => rfl) 1 _
  · show H.figure.2 = _
    rw [hH]
    show (DL.figure.map _).2 ∪ (DR.figure.map _).2 = _
    simp only [Figure.map, (figure_descending v hDL).2, (figure_descending v hDR).2,
      image_singleton]
    rw [Bool.range_eq, ← Set.insert_eq]
    refine congrArg₂ insert ?_ (congrArg singleton ?_) <;>
    refine Prod.ext (funext fun q => ?_) rfl
    · simp only [Function.comp_apply, domRestrict_apply, pairSquare, pairCentre, mirrorCurves,
        sourceLegs, PlanarCurves.square, horseCoord, Block.tube, Block.lHalf, Block.app_rect,
        Bool.false_eq_true, if_false]
      rw [show (-1 / 2 + ε * (q.1.1 - 1 / 2) : ℝ) = -(1 / 2 + ε * (1 - q.1.1 - 1 / 2)) by ring]
      have hd : flatDrop (1 / 2 + ε * (1 - q.1.1 - 1 / 2)) = 1 / 2 :=
        flatDrop_eq_half (Or.inl (by
          nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ 1 - (1 - q.1.1 - 1 / 2) ^ 2 by
            nlinarith [q.2.1.1, q.2.1.2])]))
      simp only [bend, flatProfile, bendSide_neg one_pos, flatDrop_neg, hd]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
    · simp only [Function.comp_apply, domRestrict_apply, pairSquare, pairCentre, sourceLegs,
        PlanarCurves.square, horseCoord, Block.tube, Block.rHalf, Block.app_rect, if_true]
      have hd : flatDrop (1 / 2 + ε * (q.1.1 - 1 / 2)) = 1 / 2 :=
        flatDrop_eq_half (Or.inl (by
          nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ 1 - (q.1.1 - 1 / 2) ^ 2 by
            nlinarith [q.2.1.1, q.2.1.2])]))
      simp only [bend, flatProfile, hd]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  · have hcR : AR.IsCentred := LR.isCentred_tracks_zero _ _
    have hcL : AL.IsCentred := LL.isCentred_tracks_zero _ _
    have hT : DL.IsTensor DR H := hH
    have e := entry_presentedVal_isTensor hT hcL hc0 hcR hc0 (a := List.ofFn g)
      (a' := List.ofFn h) (b := []) (b' := [])
      (by rw [List.length_ofFn, hALdef, strandCount_strandTracks])
      (by
        rw [strandCount_evalObj (x := false) fun p hp => absurd (h0 ▸ hp) (Set.notMem_empty p),
          show (∅ : Boundary (VectorCat R n v)).pointList = [] from
            List.eq_nil_iff_forall_not_mem.2 fun p hp =>
              absurd (h0 ▸ (Boundary.mem_pointList _).1 hp) (Set.notMem_empty p)]
        rfl)
    rw [hL.entry_presentedVal hAL h0 hcL hc0 hDL, hR.entry_presentedVal hAR h0 hcR hc0 hDR] at e
    exact e

end Skein.SLnCounit

end
