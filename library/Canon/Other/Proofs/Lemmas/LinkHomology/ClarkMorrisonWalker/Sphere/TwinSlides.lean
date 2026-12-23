import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MirrorThirdTwinMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.StepMatrices
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedSecondMoveDrawn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedThirdMoveDrawn
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.StretchPieces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptSlides
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptThirdSlides
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.TwinStretch

/-!
# Twin slides

A second or third move in which the top slides adds or exchanges switched crossings at places of
both parities. So the switched move is drawn over the same disc between the switched drawings and
has twin maps, and a stretch of a sweep in which the top slides has twin movies that carry the
ends of the top to those of the top. A slide seen in the opposite bend is one seen in the bend,
as the switched move shows.

## Main results

* `Link.FarArc.IsTurnPair.exists_switched_slide`;
* `Link.FarArc.IsBend.exists_hasTwinStretch_slide`.
-/

noncomputable section

open Set
open scoped ContDiff Real
open Real (sin cos)

namespace Canon

open LinkHomology CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

namespace Link.FarArc

variable {L : Link} {F : L.FarArc} {a b : ℝ}

/-- **A slide of the top gives one between the switched drawings**, over the same set, on the
bends with the opposite angles. -/
theorem IsTurnPair.exists_switched_slide (hT : F.IsTurnPair a b) {θ θ' : ℝ} {d d' : ℝ → ℝ}
    {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d} {hd' : ContDiff ℝ ∞ d'} {hf' : F.Fits θ' d'}
    (hf₁ : F.Fits (-θ) d) (hf₁' : F.Fits (-θ') d') {D D' : LinkDiagram}
    {V : D.Drawing (F.bentLink θ d hd hf)} {V' : D'.Drawing (F.bentLink θ' d' hd' hf')}
    {U : Set (ℝ × ℝ)} (hU : ∀ p ∈ U, |p.1| < F.radius) (hmoves : F.DiffersOver θ θ' d d' U)
    (hn : sin θ ≠ 0) (hn' : sin θ' ≠ 0) (hsgn : 0 < sin θ ↔ 0 < sin θ')
    {m : ReidemeisterMove D D'} (hm : m.IsDrawnOver V V' U) (htop : F.SlidesTop a b V V' m) :
    ∃ (E E' : LinkDiagram) (W : E.Drawing (F.bentLink (-θ) d hd hf₁))
      (W' : E'.Drawing (F.bentLink (-θ') d' hd' hf₁')) (m₂ : ReidemeisterMove E E'),
      m₂.IsDrawnOver W W' U ∧ F.SlidesTop a b W W' m₂ := by
  let S := F.switching V (θ' := -θ) (hf' := hf₁) rfl (Real.cos_neg θ) (Real.sin_neg θ)
  have himage : (F.bentLink (-θ) d hd hf₁).image \ cylinderOver U =
      (F.bentLink (-θ') d' hd' hf₁').image \ cylinderOver U :=
    (hmoves.neg.image_eq (hd := hd) (hf := hf₁) (hd' := hd') (hf' := hf₁')).symm
  classical
  cases m with
  | one M => exact htop.elim
  | two M =>
    let S' := F.switching V' (θ' := -θ') (hf' := hf₁') (U := M.switchedArc (F.switched V))
      (hT.switched_two hm htop) (Real.cos_neg θ') (Real.sin_neg θ')
    let W' := S'.drawing.renumber M.newSwap
    have key : ∀ c, F.IsTopCrossing a b V' c → F.IsTopCrossing a b W'
        ((Twin.exchanged D' (M.switchedArc (F.switched V)) (fun _ => false) M.crossingA
          M.crossingB).crossing c) := fun c hc =>
      (hT.isTopCrossing_iff W').2 ((F.mem_switched_congr V' W'
        (Twin.crossingPoint_exchanged (odd := fun _ => false) S' _ _ c)).2
        ((hT.isTopCrossing_iff V').1 hc))
    refine ⟨_, _, S.drawing, W', .two M.switched, M.isDrawnOver_switched S' hm S himage
      fun p q hp he => hmoves.curve_neg_eq hf hp he, ?_, ?_⟩
    · exact (congrArg (F.IsTopCrossing a b W')
        (Equiv.swap_apply_right M.crossingA M.crossingB)).mp (key _ htop.2)
    · exact (congrArg (F.IsTopCrossing a b W')
        (Equiv.swap_apply_left M.crossingA M.crossingB)).mp (key _ htop.1)
  | three M =>
    let S' := F.switching V' (θ' := -θ') (hf' := hf₁') rfl (Real.cos_neg θ') (Real.sin_neg θ')
    obtain ⟨hA, hB, hC⟩ := htop
    obtain ⟨M₂, hM⟩ := M.exists_isThreeStep_exchanged
      (odd := fun x : Fin D.numCrossings => decide (x = M.crossingA))
      (odd' := fun y : Fin D'.numCrossings => decide (y = M.samePlace M.crossingA))
      ((hT.isTopCrossing_iff V).1 hA) ((hT.isTopCrossing_iff V).1 hB)
      (mt (hT.isTopCrossing_iff V).2 hC)
      ((hT.isSlidTriangle_three hU hm ⟨hA, hB, hC⟩).mem_switched_iff_of_sin_ne hT hn hn' hsgn)
      (fun x _ => decide_eq_decide.2 M.samePlace_injective.eq_iff)
      (fun e => M.crossing_ne.1.symm (decide_eq_decide.1 e |>.1 rfl))
    let W := S.drawing.renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB)
    have key : ∀ c, F.IsTopCrossing a b W ((Twin.exchanged D (F.switched V)
        (fun x : Fin D.numCrossings => decide (x = M.crossingA))
          M.crossingA M.crossingB).crossing c) ↔
          F.IsTopCrossing a b V c := fun c =>
      (hT.isTopCrossing_iff W).trans ((F.mem_switched_congr V W
        (Twin.crossingPoint_exchanged S _ _ c)).trans (hT.isTopCrossing_iff V).symm)
    refine ⟨_, _, W, _, .three M₂, hM.isDrawnOver_exchanged S S' hm himage
      fun p q hp he => hmoves.curve_neg_eq hf hp he, ?_, ?_, fun h₁ => hC ?_⟩
    · exact (congrArg (F.IsTopCrossing a b W) hM.crossing_crossingB).mp ((key _).2 hB)
    · exact (congrArg (F.IsTopCrossing a b W) hM.crossing_crossingA).mp ((key _).2 hA)
    · exact (key _).1 ((congrArg (F.IsTopCrossing a b W) hM.crossing_crossingC).mpr h₁)
  | mirrorThree M =>
    let S' := F.switching V' (θ' := -θ') (hf' := hf₁') rfl (Real.cos_neg θ') (Real.sin_neg θ')
    obtain ⟨hA, hB, hC⟩ := htop
    obtain ⟨M₂, hM⟩ := M.exists_isThreeStep_exchanged_mirror (T := F.switched V)
      (T' := F.switched V') (odd := fun x : Fin D.numCrossings => decide (x = M.crossingA))
      (odd' := fun y : Fin D'.numCrossings => decide (y = M.samePlace M.crossingA))
      ((hT.isTopCrossing_iff V).1 hA) ((hT.isTopCrossing_iff V).1 hB)
      (mt (hT.isTopCrossing_iff V).2 hC)
      ((hT.isSlidTriangle_mirrorThree hU hm ⟨hA, hB, hC⟩).mem_switched_iff_of_sin_ne
        hT hn hn' hsgn)
      (fun x _ => decide_eq_decide.2 M.samePlace_injective.eq_iff)
      (fun e => M.crossing_ne.1.symm (decide_eq_decide.1 e |>.1 rfl))
    let W := S.drawing.renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB)
    have key : ∀ c, F.IsTopCrossing a b W ((Twin.exchanged D (F.switched V)
        (fun x : Fin D.numCrossings => decide (x = M.crossingA))
          M.crossingA M.crossingB).crossing c) ↔
          F.IsTopCrossing a b V c := fun c =>
      (hT.isTopCrossing_iff W).trans ((F.mem_switched_congr V W
        (Twin.crossingPoint_exchanged S _ _ c)).trans (hT.isTopCrossing_iff V).symm)
    refine ⟨_, _, W, _, .mirrorThree M₂, hM.isDrawnOver_exchanged_mirror S S' hm himage
      fun p q hp he => hmoves.curve_neg_eq hf hp he, ?_, ?_, fun h₁ => hC ?_⟩
    · exact (congrArg (F.IsTopCrossing a b W) hM.crossing_crossingB).mp ((key _).2 hB)
    · exact (congrArg (F.IsTopCrossing a b W) hM.crossing_crossingA).mp ((key _).2 hA)
    · exact (key _).1 ((congrArg (F.IsTopCrossing a b W) hM.crossing_crossingC).mpr h₁)

namespace IsBend

variable {β : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {A B A' B' : Link} {h : F.IsBend β θ d}
  {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {t m m' t' s s' : ℝ} {q : ℝ × ℝ}
  {radius : ℝ} {D D' : LinkDiagram} {W : D.Drawing (h.stage s)} {V : D'.Drawing (h.stage s')}
  (hT : F.IsTurnPair a b) (hs : 0 < sin (θ s)) (hs' : 0 < sin (θ s'))
  (hU : ∀ p ∈ openRoundDisc q radius, |p.1| < F.radius)
  (hd : F.DiffersOver (θ s) (θ s') (d s) (d s') (openRoundDisc q radius))

include hT hs hs' hU hd

/-- A second move of the top is a twin stretch. -/
theorem hasTwinStretch_two (htm : t < m) (hmt : m < t')
    (hp : T.IsLocalIsotopyPiece t m (h.stage s) (h.stage s') (openRoundDisc q radius))
    (hp' : T'.IsLocalIsotopyPiece t m (h.neg.stage s) (h.neg.stage s') (openRoundDisc q radius))
    (hslice : ∀ τ ∈ Icc m t', T.IsSliceAt τ (h.stage s'))
    (hslice' : ∀ τ ∈ Icc m t', T'.IsSliceAt τ (h.neg.stage s'))
    (M : ReidemeisterTwoData D D')
    (hm : (ReidemeisterMove.two M).IsDrawnOver W V (openRoundDisc q radius))
    (htop : F.SlidesTop a b W V (.two M)) :
    h.HasTwinStretch T T' t t' W V (F.TopEnds W V) := by
  have harc := hT.switched_two hm htop
  refine h.hasTwinStretch_of_step rfl (U' := M.switchedArc (F.switched W)) harc
    (step := .move (.two M)) (step' := .move (.two M.switched)) trivial trivial htm hmt hslice
    hslice' ⟨q, radius, hp, hm⟩ ⟨q, radius, hp', M.isDrawnOver_switched _ hm (h.switching W rfl)
      hd.neg.image_eq.symm fun p p' hp he => hd.curve_neg_eq (h.fits s) hp he⟩
    (M.hasMatrix_move _ _) (ReidemeisterTwoData.hasMatrix_move _ _ M.switched)
    (M.isTwoStep_switched _ _ (fun c hc => hT.oddPlace_old_two hs' hU hm htop hc)
      (hT.oddPlace_ne_two hs' hU hm htop)).isTwinMap (hT.switchedWrithe_two hm htop)
    fun p p₁ p' p₁' ⟨h₀, h₁, h₀', h₁'⟩ => ?_
  obtain ⟨hi, hc⟩ := hT.isTopEnd_two hs hs' hU hm h₀ h₀'
  obtain ⟨hi₁, hc₁⟩ := hT.isTopEnd_two hs hs' hU hm h₁ h₁'
  exact (carriesPair_two M hi hi₁ hc hc₁).kept

/-- So is a second move of the top undone. -/
theorem hasTwinStretch_two_back (htm : t < m) (hmt : m < t')
    (hp : T.IsLocalIsotopyPiece m t' (h.stage s) (h.stage s') (openRoundDisc q radius))
    (hp' : T'.IsLocalIsotopyPiece m t' (h.neg.stage s) (h.neg.stage s') (openRoundDisc q radius))
    (hslice : ∀ τ ∈ Icc t m, T.IsSliceAt τ (h.stage s))
    (hslice' : ∀ τ ∈ Icc t m, T'.IsSliceAt τ (h.neg.stage s))
    (hend : T.IsSliceAt t' (h.stage s')) (hend' : T'.IsSliceAt t' (h.neg.stage s'))
    (M : ReidemeisterTwoData D' D)
    (hm : (ReidemeisterMove.two M).IsDrawnOver V W (openRoundDisc q radius))
    (htop : F.SlidesTop a b V W (.two M)) :
    h.HasTwinStretch T T' t t' W V (F.TopEnds W V) := by
  have harc := hT.switched_two hm htop
  refine h.hasTwinStretch_of_step_back (U := M.switchedArc (F.switched V)) harc rfl
    (step := .unmove (.two M)) (step' := .unmove (.two M.switched)) trivial trivial htm hmt hslice
    hslice' hend hend' ⟨q, radius, hp, hm⟩ ⟨q, radius, hp', M.isDrawnOver_switched _ hm
      (h.switching V rfl) hd.neg.image_eq fun p p' hp he => hd.symm.curve_neg_eq (h.fits s') hp he⟩
    (M.hasMatrix_unmove _ _) (ReidemeisterTwoData.hasMatrix_unmove _ _ M.switched)
    (M.isTwoStep_switched _ _ (fun c hc => hT.oddPlace_old_two hs hU hm htop hc)
      (hT.oddPlace_ne_two hs hU hm htop)).isTwinMap_retract (hT.switchedWrithe_two hm htop).symm
    fun p p₁ p' p₁' ⟨h₀, h₁, h₀', h₁'⟩ => ?_
  obtain ⟨hi, hc⟩ := hT.isTopEnd_two hs' hs hU hm h₀' h₀
  obtain ⟨hi₁, hc₁⟩ := hT.isTopEnd_two hs' hs hU hm h₁' h₁
  exact (carriesPair_retract M hi hi₁ hc hc₁).kept

variable (htm : t < m) (hmm : m < m') (hmt : m' < t')
  (hp : T.IsLocalIsotopyPiece m m' (h.stage s) (h.stage s') (openRoundDisc q radius))
  (hp' : T'.IsLocalIsotopyPiece m m' (h.neg.stage s) (h.neg.stage s') (openRoundDisc q radius))
  (hslice : ∀ τ ∈ Icc t m, T.IsSliceAt τ (h.stage s))
  (hslice' : ∀ τ ∈ Icc t m, T'.IsSliceAt τ (h.neg.stage s))
  (hend : ∀ τ ∈ Icc m' t', T.IsSliceAt τ (h.stage s'))
  (hend' : ∀ τ ∈ Icc m' t', T'.IsSliceAt τ (h.neg.stage s'))

include htm hmm hmt hp hp' hslice hslice' hend hend'

/-- A third move of the top is a twin stretch. -/
theorem hasTwinStretch_three (M : ReidemeisterThreeData D D')
    (hm : (ReidemeisterMove.three M).IsDrawnOver W V (openRoundDisc q radius))
    (htop : F.SlidesTop a b W V (.three M)) :
    h.HasTwinStretch T T' t t' W V (F.TopEnds W V) := by
  have hS := hT.isSlidTriangle_three hU hm htop
  obtain ⟨M₂, hM⟩ := M.exists_isThreeStep_exchanged (odd := F.oddPlace W) (odd' := F.oddPlace V)
    ((hT.isTopCrossing_iff W).1 htop.1) ((hT.isTopCrossing_iff W).1 htop.2.1)
    (mt (hT.isTopCrossing_iff W).2 htop.2.2) (hS.mem_switched_iff hT hs hs')
    (fun x hx => hS.oddPlace_eq hT hs hs' hx)
    (fun e => hS.oddPlace_ne hT hs
      (e.trans (congrArg (F.oddPlace W) (congrArg Prod.fst M.edge_ab).symm)))
  obtain ⟨φ, G, φ₂, G', ⟨hφ, -, hG, hGe⟩, ⟨hφ', -, hG', hGe'⟩, htwin, hcarry⟩ :=
    hM.exists_isTwinMap (k := ℤ) (hD := W.isPlanar_ofLinkDiagram)
      (hD' := V.isPlanar_ofLinkDiagram)
      (hE := ((h.switching W rfl).drawing.renumber (m := D.numCrossings) _).isPlanar_ofLinkDiagram)
      (hE' :=
        ((h.switching V rfl).drawing.renumber (m := D'.numCrossings) _).isPlanar_ofLinkDiagram)
  refine h.hasTwinStretch_of_step_both rfl rfl (step := .move (.three M))
    (step' := .move (.three M₂)) trivial trivial htm hmm hmt hslice hslice' hend hend'
    ⟨q, radius, hp, hm⟩ ⟨q, radius, hp', hM.isDrawnOver_exchanged _ _ hm hd.neg.image_eq.symm
      fun p p' hp he => hd.curve_neg_eq (h.fits s) hp he⟩
    ⟨hG, φ, hφ, hGe⟩ ⟨hG', φ₂, hφ', hGe'⟩ htwin (hS.switchedWrithe_eq hT hs hs')
    fun p p₁ p' p₁' ⟨h₀, h₁, h₀', h₁'⟩ => ?_
  obtain ⟨hi, rfl⟩ := hT.isTopEnd_three hU hm htop hs hs' h₀ h₀'
  obtain ⟨hi₁, rfl⟩ := hT.isTopEnd_three hU hm htop hs hs' h₁ h₁'
  exact hcarry p p₁ hi hi₁

/-- So is a third move of the top undone. -/
theorem hasTwinStretch_three_back (M : ReidemeisterThreeData D' D)
    (hm : (ReidemeisterMove.three M).IsDrawnOver V W (openRoundDisc q radius))
    (htop : F.SlidesTop a b V W (.three M)) :
    h.HasTwinStretch T T' t t' W V (F.TopEnds W V) := by
  have hS := hT.isSlidTriangle_three hU hm htop
  obtain ⟨M₂, hM⟩ := M.exists_isThreeStep_exchanged (odd := F.oddPlace V) (odd' := F.oddPlace W)
    ((hT.isTopCrossing_iff V).1 htop.1) ((hT.isTopCrossing_iff V).1 htop.2.1)
    (mt (hT.isTopCrossing_iff V).2 htop.2.2) (hS.mem_switched_iff hT hs' hs)
    (fun x hx => hS.oddPlace_eq hT hs' hs hx)
    (fun e => hS.oddPlace_ne hT hs'
      (e.trans (congrArg (F.oddPlace V) (congrArg Prod.fst M.edge_ab).symm)))
  obtain ⟨φ, G, φ₂, G', ⟨hφ, -, hG, hGe⟩, ⟨hφ', -, hG', hGe'⟩, htwin, hcarry⟩ :=
    hM.exists_isTwinMap_inverse (k := ℤ) (hD := V.isPlanar_ofLinkDiagram)
      (hD' := W.isPlanar_ofLinkDiagram)
      (hE := ((h.switching V rfl).drawing.renumber (m := D'.numCrossings) _).isPlanar_ofLinkDiagram)
      (hE' :=
        ((h.switching W rfl).drawing.renumber (m := D.numCrossings) _).isPlanar_ofLinkDiagram)
  refine h.hasTwinStretch_of_step_both rfl rfl (step := .unmove (.three M))
    (step' := .unmove (.three M₂)) trivial trivial htm hmm hmt hslice hslice' hend hend'
    ⟨q, radius, hp, hm⟩ ⟨q, radius, hp', hM.isDrawnOver_exchanged _ _ hm hd.neg.image_eq
      fun p p' hp he => hd.symm.curve_neg_eq (h.fits s') hp he⟩
    ⟨hG, φ, hφ, hGe⟩ ⟨hG', φ₂, hφ', hGe'⟩ htwin (hS.switchedWrithe_eq hT hs' hs).symm
    fun p p₁ p' p₁' ⟨h₀, h₁, h₀', h₁'⟩ => ?_
  obtain ⟨hi, rfl⟩ := hT.isTopEnd_three hU hm htop hs' hs h₀' h₀
  obtain ⟨hi₁, rfl⟩ := hT.isTopEnd_three hU hm htop hs' hs h₁' h₁
  exact hcarry p' p₁' hi hi₁

/-- A third move of the top in the second configuration is a twin stretch. -/
theorem hasTwinStretch_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hm : (ReidemeisterMove.mirrorThree M).IsDrawnOver W V (openRoundDisc q radius))
    (htop : F.SlidesTop a b W V (.mirrorThree M)) :
    h.HasTwinStretch T T' t t' W V (F.TopEnds W V) := by
  have hS := hT.isSlidTriangle_mirrorThree hU hm htop
  obtain ⟨M₂, hM⟩ := M.exists_isThreeStep_exchanged_mirror (T := F.switched W)
    (T' := F.switched V) (odd := F.oddPlace W) (odd' := F.oddPlace V)
    ((hT.isTopCrossing_iff W).1 htop.1) ((hT.isTopCrossing_iff W).1 htop.2.1)
    (mt (hT.isTopCrossing_iff W).2 htop.2.2) (hS.mem_switched_iff hT hs hs')
    (fun x hx => hS.oddPlace_eq hT hs hs' hx)
    (by
      have e := congrArg Prod.fst
        ((ReidemeisterThreeData.edge_rotateSlots_mirrorShift D (M.crossingA, M.s)).trans
          (congrArg _ M.edge_ab))
      exact fun e' => hS.oddPlace_ne hT hs (e'.trans (congrArg (F.oddPlace W) e).symm))
  obtain ⟨φ, G, φ₂, G', ⟨hφ, -, hG, hGe⟩, ⟨hφ', -, hG', hGe'⟩, htwin, hcarry⟩ :=
    hM.exists_isTwinMap_mirror (k := ℤ) (hD := W.isPlanar_ofLinkDiagram)
      (hD' := V.isPlanar_ofLinkDiagram)
      (hE := ((h.switching W rfl).drawing.renumber (m := D.numCrossings) _).isPlanar_ofLinkDiagram)
      (hE' :=
        ((h.switching V rfl).drawing.renumber (m := D'.numCrossings) _).isPlanar_ofLinkDiagram)
  refine h.hasTwinStretch_of_step_both rfl rfl (step := .move (.mirrorThree M))
    (step' := .move (.mirrorThree M₂)) trivial trivial htm hmm hmt hslice hslice' hend hend'
    ⟨q, radius, hp, hm⟩ ⟨q, radius, hp', hM.isDrawnOver_exchanged_mirror _ _ hm
      hd.neg.image_eq.symm fun p p' hp he => hd.curve_neg_eq (h.fits s) hp he⟩
    ⟨hG, φ, hφ, hGe⟩ ⟨hG', φ₂, hφ', hGe'⟩ htwin (hS.switchedWrithe_eq hT hs hs')
    fun p p₁ p' p₁' ⟨h₀, h₁, h₀', h₁'⟩ => ?_
  obtain ⟨u, rfl, hi, rfl⟩ := hT.isTopEnd_mirrorThree hU hm htop hs hs' h₀ h₀'
  obtain ⟨u₁, rfl, hi₁, rfl⟩ := hT.isTopEnd_mirrorThree hU hm htop hs hs' h₁ h₁'
  exact hcarry u u₁ hi hi₁

/-- So is one undone. -/
theorem hasTwinStretch_mirrorThree_back (M : ReidemeisterThreeData D'.mirror D.mirror)
    (hm : (ReidemeisterMove.mirrorThree M).IsDrawnOver V W (openRoundDisc q radius))
    (htop : F.SlidesTop a b V W (.mirrorThree M)) :
    h.HasTwinStretch T T' t t' W V (F.TopEnds W V) := by
  have hS := hT.isSlidTriangle_mirrorThree hU hm htop
  obtain ⟨M₂, hM⟩ := M.exists_isThreeStep_exchanged_mirror (T := F.switched V)
    (T' := F.switched W) (odd := F.oddPlace V) (odd' := F.oddPlace W)
    ((hT.isTopCrossing_iff V).1 htop.1) ((hT.isTopCrossing_iff V).1 htop.2.1)
    (mt (hT.isTopCrossing_iff V).2 htop.2.2) (hS.mem_switched_iff hT hs' hs)
    (fun x hx => hS.oddPlace_eq hT hs' hs hx)
    (by
      have e := congrArg Prod.fst
        ((ReidemeisterThreeData.edge_rotateSlots_mirrorShift D' (M.crossingA, M.s)).trans
          (congrArg _ M.edge_ab))
      exact fun e' => hS.oddPlace_ne hT hs' (e'.trans (congrArg (F.oddPlace V) e).symm))
  obtain ⟨φ, G, φ₂, G', ⟨hφ, -, hG, hGe⟩, ⟨hφ', -, hG', hGe'⟩, htwin, hcarry⟩ :=
    hM.exists_isTwinMap_mirror_inverse (k := ℤ) (hD := V.isPlanar_ofLinkDiagram)
      (hD' := W.isPlanar_ofLinkDiagram)
      (hE := ((h.switching V rfl).drawing.renumber (m := D'.numCrossings) _).isPlanar_ofLinkDiagram)
      (hE' :=
        ((h.switching W rfl).drawing.renumber (m := D.numCrossings) _).isPlanar_ofLinkDiagram)
  refine h.hasTwinStretch_of_step_both rfl rfl (step := .unmove (.mirrorThree M))
    (step' := .unmove (.mirrorThree M₂)) trivial trivial htm hmm hmt hslice hslice' hend hend'
    ⟨q, radius, hp, hm⟩ ⟨q, radius, hp', hM.isDrawnOver_exchanged_mirror _ _ hm hd.neg.image_eq
      fun p p' hp he => hd.symm.curve_neg_eq (h.fits s') hp he⟩
    ⟨hG, φ, hφ, hGe⟩ ⟨hG', φ₂, hφ', hGe'⟩ htwin (hS.switchedWrithe_eq hT hs' hs).symm
    fun p p₁ p' p₁' ⟨h₀, h₁, h₀', h₁'⟩ => ?_
  obtain ⟨u, rfl, hi, rfl⟩ := hT.isTopEnd_mirrorThree hU hm htop hs' hs h₀' h₀
  obtain ⟨u₁, rfl, hi₁, rfl⟩ := hT.isTopEnd_mirrorThree hU hm htop hs' hs h₁' h₁
  exact hcarry u u₁ hi hi₁

omit hT hs hs' hU hd htm hmm hmt hp hp' hslice hslice' hend hend'

/-- **A stretch in which the top slides has twin movies** from any drawing at its start; they
carry the ends of the top to those of the top. -/
theorem exists_hasTwinStretch_slide (h : F.IsBend β θ d) (hT : F.IsTurnPair a b)
    (hL : L.IsGeneric) {φ : ℝ → ℝ} (hφ : Continuous φ) {c c' m₁ m₂ : ℝ} (htm : t < m₁)
    (hmm : m₁ < m₂) (hmt : m₂ < t') (hrest : ∀ τ ∈ Icc t m₁, φ τ = c)
    (hmid : ∀ τ ∈ Icc m₁ m₂, φ τ ∈ Icc c c') (hrest' : ∀ τ ∈ Icc m₂ t', φ τ = c')
    (hsl : ∀ τ ∈ Icc t t', T.IsSliceAt τ (h.stage (φ τ)))
    (hsl' : ∀ τ ∈ Icc t t', T'.IsSliceAt τ (h.neg.stage (φ τ)))
    (hS : F.IsSlideStretch a b h c c') (hclear : F.IsClear fun x => cos (θ c) + d c x)
    {D : LinkDiagram} (V : D.Drawing (h.stage c)) :
    ∃ (D' : LinkDiagram) (V' : D'.Drawing (h.stage c')),
      h.HasTwinStretch T T' t t' V V' (F.TopEnds V V') := by
  obtain ⟨σ, hσ⟩ := hS
  have hθ := hσ.1
  obtain ⟨q, r, hdiff, hout, hout', D₀, D₀', V₀, V₀', hstrip, hmoves⟩ := hσ.differsOver
  have hcc : c ≤ c' := by
    have := hmid m₂ (right_mem_Icc.2 hmm.le)
    rw [hrest' m₂ (left_mem_Icc.2 hmt.le)] at this
    exact this.1
  have hd := hdiff c' (right_mem_Icc.2 hcc)
  have hsc : 0 < sin (θ c) := by rw [hθ c (left_mem_Icc.2 hcc)]; simp
  have hsc' : 0 < sin (θ c') := by rw [hθ c' (right_mem_Icc.2 hcc)]; simp
  -- drawings of the bend between which the top slides
  obtain ⟨E, E', W, W', hm⟩ : ∃ (E E' : LinkDiagram) (W : E.Drawing (h.stage c))
      (W' : E'.Drawing (h.stage c')),
      (∃ m : ReidemeisterMove E E',
          m.IsDrawnOver W W' (openRoundDisc q r) ∧ F.SlidesTop a b W W' m) ∨
        ∃ m : ReidemeisterMove E' E,
          m.IsDrawnOver W' W (openRoundDisc q r) ∧ F.SlidesTop a b W' W m := by
    cases σ
    · exact ⟨_, _, V₀, V₀', hmoves⟩
    have hneg : ∀ s ∈ Icc c c', sin ((-θ) s) ≠ 0 ∧ ¬0 < sin ((-θ) s) := fun s hs => by
      simp [hθ s hs]
    obtain ⟨hn, hn₀⟩ := hneg c (left_mem_Icc.2 hcc)
    obtain ⟨hn', hn₀'⟩ := hneg c' (right_mem_Icc.2 hcc)
    have e : ∀ s, h.neg.neg.stage s = h.stage s := fun s => by simp [IsBend.stage]
    rw [← e c, ← e c']
    rcases hmoves with ⟨m, hm, htop⟩ | ⟨m, hm, htop⟩
    · obtain ⟨E, E', W, W', m₂, hm₂⟩ := hT.exists_switched_slide (hf := h.neg.fits c)
        (hf' := h.neg.fits c') (h.neg.neg.fits c) (h.neg.neg.fits c') hstrip hd.neg hn hn'
        (iff_of_false hn₀ hn₀') hm htop
      exact ⟨E, E', W, W', .inl ⟨m₂, hm₂⟩⟩
    · obtain ⟨E, E', W, W', m₂, hm₂⟩ := hT.exists_switched_slide (hf := h.neg.fits c')
        (hf' := h.neg.fits c) (h.neg.neg.fits c') (h.neg.neg.fits c) hstrip hd.neg.symm hn' hn
        (iff_of_false hn₀' hn₀) hm htop
      exact ⟨E', E, W', W, .inr ⟨m₂, hm₂⟩⟩
  -- the times of the regular part and the pieces of the cobordisms
  obtain ⟨n, htn, hnm⟩ := exists_between htm
  have hval : ∀ τ ∈ Icc t t', φ τ ∈ Icc c c' := fun τ hτ => by
    rcases le_total τ m₁ with h₁ | h₁
    · rw [hrest τ ⟨hτ.1, h₁⟩]; exact left_mem_Icc.2 hcc
    rcases le_total τ m₂ with h₂ | h₂
    · exact hmid τ ⟨h₁, h₂⟩
    · rw [hrest' τ ⟨h₂, hτ.2⟩]; exact right_mem_Icc.2 hcc
  have hat : ∀ τ ∈ Icc t t', ∀ s, φ τ = s →
      T.IsSliceAt τ (h.stage s) ∧ T'.IsSliceAt τ (h.neg.stage s) := by
    rintro τ hτ _ rfl
    exact ⟨hsl τ hτ, hsl' τ hτ⟩
  have hpiece : ∀ x y, t ≤ x → x ≤ y → y ≤ t' → φ x = c → φ y = c' →
      T.IsLocalIsotopyPiece x y (h.stage c) (h.stage c') (openRoundDisc q r) ∧
        T'.IsLocalIsotopyPiece x y (h.neg.stage c) (h.neg.stage c') (openRoundDisc q r) := by
    intro x y hx hxy hy ex ey
    have hI : ∀ τ ∈ Icc x y, τ ∈ Icc t t' := fun τ hτ => ⟨hx.trans hτ.1, hτ.2.trans hy⟩
    have key := h.isLocalIsotopyPiece hφ hxy (fun τ hτ => hsl τ (hI τ hτ))
      (U := openRoundDisc q r) (fun τ hτ => ex.symm ▸ hdiff _ (hval τ (hI τ hτ))) (ex.symm ▸ hout)
    have key' := h.neg.isLocalIsotopyPiece hφ hxy (fun τ hτ => hsl' τ (hI τ hτ))
      (U := openRoundDisc q r) (fun τ hτ => ex.symm ▸ (hdiff _ (hval τ (hI τ hτ))).neg)
      (ex.symm ▸ hout')
    rw [ex, ey] at key key'
    exact ⟨key, key'⟩
  have hc₀ : ∀ τ ∈ Icc n m₁, T.IsSliceAt τ (h.stage c) ∧ T'.IsSliceAt τ (h.neg.stage c) :=
    fun τ hτ => hat τ ⟨htn.le.trans hτ.1, (hτ.2.trans hmm.le).trans hmt.le⟩ c
      (hrest τ ⟨htn.le.trans hτ.1, hτ.2⟩)
  have hc₁ : ∀ τ ∈ Icc m₂ t', T.IsSliceAt τ (h.stage c') ∧ T'.IsSliceAt τ (h.neg.stage c') :=
    fun τ hτ => hat τ ⟨(htm.le.trans hmm.le).trans hτ.1, hτ.2⟩ c' (hrest' τ hτ)
  have hn₁ : φ n = c := hrest n ⟨htn.le, hnm.le⟩
  have hm₁ : φ m₁ = c := hrest m₁ (right_mem_Icc.2 htm.le)
  have hm₂ : φ m₂ = c' := hrest' m₂ (left_mem_Icc.2 hmt.le)
  have hsl₀ : ∀ τ ∈ Icc t n, T.IsSliceAt τ (h.stage c) ∧ T'.IsSliceAt τ (h.neg.stage c) :=
    fun τ hτ => hat τ ⟨hτ.1, hτ.2.trans ((hnm.trans (hmm.trans hmt)).le)⟩ c
      (hrest τ ⟨hτ.1, hτ.2.trans hnm.le⟩)
  obtain ⟨M, hsw, -, -⟩ := h.exists_hasTwinStretch_regular hT hL (contDiff_const (c := c)) htn rfl
    rfl (fun _ _ => hclear) (fun τ hτ => (hsl₀ τ hτ).1) (fun τ hτ => (hsl₀ τ hτ).2) V W
  have hreg := h.hasTwinStretch_regular_topEnds hT hL (contDiff_const (c := c)) htn rfl rfl
    (fun _ _ => hclear) (fun τ hτ => (hsl₀ τ hτ).1) (fun τ hτ => (hsl₀ τ hτ).2) V W hsc hsc
  -- the slide
  suffices h.HasTwinStretch T T' n t' W W' (F.TopEnds W W') by
    refine ⟨E', W', (hreg.trans this).mono fun p p₁ p' p₁' ⟨h₀, h₁, h₀', h₁'⟩ => ?_⟩
    have hne : (F.switched W).Nonempty :=
      ⟨M.crossing h₀.choose, hsw ▸ Finset.mem_map_of_mem _ h₀.choose_spec.1⟩
    obtain ⟨u, hu⟩ := F.exists_isTopEnd W hne false
    obtain ⟨v, hv⟩ := F.exists_isTopEnd W hne true
    exact ⟨u, v, ⟨h₀, h₁, hu, hv⟩, hu, hv, h₀', h₁'⟩
  obtain ⟨htwo, htwo'⟩ := hpiece n m₂ htn.le (hnm.trans hmm).le hmt.le hn₁ hm₂
  obtain ⟨htwob, htwob'⟩ := hpiece m₁ t' htm.le (hmm.trans hmt).le le_rfl hm₁
    (hrest' t' (right_mem_Icc.2 hmt.le))
  obtain ⟨hp, hp'⟩ := hpiece m₁ m₂ htm.le hmm.le hmt.le hm₁ hm₂
  have hnm₂ := hnm.trans hmm
  have hm₁t := hmm.trans hmt
  rcases hm with ⟨m, hm, htop⟩ | ⟨m, hm, htop⟩
  · cases m with
    | one M => exact htop.elim
    | two M =>
      exact h.hasTwinStretch_two hT hsc hsc' hstrip hd hnm₂ hmt htwo htwo'
        (fun τ hτ => (hc₁ τ hτ).1) (fun τ hτ => (hc₁ τ hτ).2) M hm htop
    | three M =>
      exact h.hasTwinStretch_three hT hsc hsc' hstrip hd hnm hmm hmt hp hp'
        (fun τ hτ => (hc₀ τ hτ).1) (fun τ hτ => (hc₀ τ hτ).2) (fun τ hτ => (hc₁ τ hτ).1)
        (fun τ hτ => (hc₁ τ hτ).2) M hm htop
    | mirrorThree M =>
      exact h.hasTwinStretch_mirrorThree hT hsc hsc' hstrip hd hnm hmm hmt hp hp'
        (fun τ hτ => (hc₀ τ hτ).1) (fun τ hτ => (hc₀ τ hτ).2) (fun τ hτ => (hc₁ τ hτ).1)
        (fun τ hτ => (hc₁ τ hτ).2) M hm htop
  · cases m with
    | one M => exact htop.elim
    | two M =>
      exact h.hasTwinStretch_two_back hT hsc hsc' hstrip hd hnm hm₁t htwob htwob'
        (fun τ hτ => (hc₀ τ hτ).1) (fun τ hτ => (hc₀ τ hτ).2)
        (hc₁ t' (right_mem_Icc.2 hmt.le)).1 (hc₁ t' (right_mem_Icc.2 hmt.le)).2 M hm htop
    | three M =>
      exact h.hasTwinStretch_three_back hT hsc hsc' hstrip hd hnm hmm hmt hp hp'
        (fun τ hτ => (hc₀ τ hτ).1) (fun τ hτ => (hc₀ τ hτ).2) (fun τ hτ => (hc₁ τ hτ).1)
        (fun τ hτ => (hc₁ τ hτ).2) M hm htop
    | mirrorThree M =>
      exact h.hasTwinStretch_mirrorThree_back hT hsc hsc' hstrip hd hnm hmm hmt hp hp'
        (fun τ hτ => (hc₀ τ hτ).1) (fun τ hτ => (hc₀ τ hτ).2) (fun τ hτ => (hc₁ τ hτ).1)
        (fun τ hτ => (hc₁ τ hτ).2) M hm htop

end IsBend

end Link.FarArc

end Canon

end
