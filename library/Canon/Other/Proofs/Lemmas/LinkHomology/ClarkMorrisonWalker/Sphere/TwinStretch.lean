import Canon.Other.Proofs.Lemmas.Knot.Cobordism.ElementaryExamples
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.KeptCarry
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MovieSegments
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.StepMatrices
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedThirdMoveDrawn
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.RegularStretch
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptTop

/-!
# Twin stretches of movies

A stretch of a sweep has twin movies if a movie of the bend between two drawings and one of the
opposite bend between the switched drawings have matrices that are twins for the switched
crossings, the first carrying given pairs of points along where the height is kept, and the sum of
their signs is kept. Such stretches compose. A regular stretch is one, and so is a step between
twins whose renumbered ends are renumbered back. Where the top is over, a regular stretch carries
the ends of the top along.

## Main definitions

* `Link.FarArc.TopEnds`, `Link.FarArc.IsBend.HasTwinStretch`.

## Main results

* `Link.FarArc.IsBend.HasTwinStretch.trans`;
* `Link.FarArc.IsBend.exists_hasTwinStretch_regular`,
  `Link.FarArc.IsBend.hasTwinStretch_regular_topEnds`;
* `Link.FarArc.IsBend.hasTwinStretch_of_step`, `Link.FarArc.IsBend.hasTwinStretch_of_step_back`,
  `Link.FarArc.IsBend.hasTwinStretch_of_step_both`.
-/

noncomputable section

open Set
open scoped ContDiff
open Real (sin cos)

namespace Canon

open LinkHomology CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

namespace Link.FarArc

section Carried

variable {D E : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}
  {arc : Finset (Fin D.numCrossings)} {arc' : Finset (Fin E.numCrossings)}
  {G : allStates ℤ hD ⟶ allStates ℤ hE} {p q : MarkedPoint D.toUnorientedDiagram}
  {p' q' : MarkedPoint E.toUnorientedDiagram}

private theorem kept_id_comp (h : CarriesPairKept arc arc' G p q p' q') :
    CarriesPairKept arc arc' (𝟙 _ ≫ G) p q p' q' := by
  rwa [Category.id_comp]

/-- The identity relabelling carries every pair to itself. -/
private theorem kept_relabel_id (p q : MarkedPoint D.toUnorientedDiagram) :
    CarriesPairKept arc arc
      (MovieStep.relabelEntry ℤ hD hD D.identityRelabelling : allStates ℤ hD ⟶ allStates ℤ hD)
      p q p q := by
  have hid : ∀ u, D.identityRelabelling.point u = u := by rintro (x | k) <;> rfl
  simpa only [hid] using (carriesPair_relabel ℤ hD D.identityRelabelling p q).kept

/-- The identity relabelling keeps every height. -/
private theorem relabel_id_eq_zero {arc : Finset (Fin D.numCrossings)}
    (B C : Finset (Fin D.numCrossings)) (h : restHeight arc C < restHeight arc B) :
    (MovieStep.relabelEntry ℤ hD hD D.identityRelabelling : allStates ℤ hD ⟶ allStates ℤ hD) B C =
      0 :=
  if_neg fun e => h.ne (congrArg (restHeight arc) (e.trans Finset.image_id))

private theorem eq_zero_id_comp
    (h : ∀ B C, restHeight arc' C < restHeight arc B → G B C = 0) (B : Finset (Fin D.numCrossings))
    (C : Finset (Fin E.numCrossings)) (hlt : restHeight arc' C < restHeight arc B) :
    (𝟙 _ ≫ G) B C = 0 := by
  rw [Category.id_comp]
  exact h B C hlt

end Carried

variable {L : Link} {F : L.FarArc} {β : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ}
  {A B A' B' : Link} {D D' D'' : LinkDiagram}

variable (F) in
/-- Both ends of the top in one drawing and in another. -/
def TopEnds {K K' : Link} (V : D.Drawing K) (V' : D'.Drawing K')
    (p q : MarkedPoint D.toUnorientedDiagram) (p' q' : MarkedPoint D'.toUnorientedDiagram) : Prop :=
  F.IsTopEnd V false p ∧ F.IsTopEnd V true q ∧ F.IsTopEnd V' false p' ∧ F.IsTopEnd V' true q'

/-- Movies of a bend and of the opposite one between drawings and their switched drawings, with
twin matrices, over crossings whose signs have a constant sum; the first matrix carries the pairs
of points related by `P` along where the height is kept. -/
def IsBend.HasTwinStretch (h : F.IsBend β θ d) (T : LinkCobordism A B) (T' : LinkCobordism A' B')
    (t t' : ℝ) {s s' : ℝ} (V : D.Drawing (h.stage s)) (V' : D'.Drawing (h.stage s'))
    (P : MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram →
      MarkedPoint D'.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop) : Prop :=
  ∃ (U : Finset (Fin D.numCrossings)) (hU : F.switched V = U)
    (U' : Finset (Fin D'.numCrossings)) (hU' : F.switched V' = U')
    (J : Movie T t V t' V')
    (J' : Movie T' t (h.switching V hU).drawing t' (h.switching V' hU').drawing)
    (G : allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ V'.isPlanar_ofLinkDiagram)
    (G' : allStates ℤ (h.switching V hU).drawing.isPlanar_ofLinkDiagram ⟶
      allStates ℤ (h.switching V' hU').drawing.isPlanar_ofLinkDiagram),
    J.HasNoMorseStep ∧ J'.HasNoMorseStep ∧ J.HasMatrix G ∧ J'.HasMatrix G' ∧
      Twin.IsTwinMap (Twin.switchSet D U (F.oddPlace V)) (Twin.switchSet D' U' (F.oddPlace V')) ℤ
        G G' ∧
      F.switchedWrithe V' = F.switchedWrithe V ∧
      ∀ p q p' q', P p q p' q' → CarriesPairKept U U' G p q p' q'

namespace IsBend

variable {h : F.IsBend β θ d} {T : LinkCobordism A B} {T' : LinkCobordism A' B'}
  {t m t' : ℝ} {s r s' : ℝ}

/-- Twin stretches compose. -/
theorem HasTwinStretch.trans {V : D.Drawing (h.stage s)} {W : D'.Drawing (h.stage r)}
    {V' : D''.Drawing (h.stage s')} {P₁ P₂}
    (h₁ : h.HasTwinStretch T T' t m V W P₁) (h₂ : h.HasTwinStretch T T' m t' W V' P₂) :
    h.HasTwinStretch T T' t t' V V'
      fun p q p' q' => ∃ u v, P₁ p q u v ∧ P₂ u v p' q' := by
  obtain ⟨U, hU, U', rfl, J, J', G, G', hJ, hJ', hG, hG', htwin, hw, hc⟩ := h₁
  obtain ⟨U₂, rfl, U'', hU'', K, K', H, H', hK, hK', hH, hH', htwin₂, hw₂, hc₂⟩ := h₂
  exact ⟨U, hU, U'', hU'', J.append K, J'.append K', G ≫ H, G' ≫ H', hJ.append hK,
    hJ'.append hK', hG.append hH, hG'.append hH', htwin.comp htwin₂, hw₂.trans hw,
    fun p q p' q' ⟨u, v, e, e₂⟩ => (hc _ _ _ _ e).comp (hc₂ _ _ _ _ e₂) htwin.eq_zero
      htwin₂.eq_zero⟩

/-- Fewer pairs are carried as well. -/
theorem HasTwinStretch.mono {V : D.Drawing (h.stage s)} {V' : D'.Drawing (h.stage s')} {P P'}
    (h₁ : h.HasTwinStretch T T' t t' V V' P) (hP : ∀ p q p' q', P' p q p' q' → P p q p' q') :
    h.HasTwinStretch T T' t t' V V' P' := by
  obtain ⟨U, hU, U', hU', J, J', G, G', hJ, hJ', hG, hG', htwin, hw, hc⟩ := h₁
  exact ⟨U, hU, U', hU', J, J', G, G', hJ, hJ', hG, hG', htwin, hw,
    fun p q p' q' e => hc p q p' q' (hP p q p' q' e)⟩

/-- **A regular stretch has twin movies** between any drawings at its ends, which carry all pairs
along the relabelling; it keeps the switched crossings and their order along the axis. -/
theorem exists_hasTwinStretch_regular (h : F.IsBend β θ d) {a b : ℝ} (hT : F.IsTurnPair a b)
    (hL : L.IsGeneric) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (htt : t < t') (hs : φ t = s)
    (hs' : φ t' = s') (hclear : ∀ τ ∈ Icc t t', F.IsClear fun x => cos (θ (φ τ)) + d (φ τ) x)
    (hslice : ∀ τ ∈ Icc t t', T.IsSliceAt τ (h.stage (φ τ)))
    (hslice' : ∀ τ ∈ Icc t t', T'.IsSliceAt τ (h.neg.stage (φ τ)))
    (V : D.Drawing (h.stage s)) (V' : D'.Drawing (h.stage s')) :
    ∃ M : D.Relabelling D', F.switched V' = (F.switched V).map M.crossing.toEmbedding ∧
      (∀ c ∈ F.switched V, ∀ c' ∈ F.switched V,
        ((V'.crossingPoint (M.crossing c)).1 < (V'.crossingPoint (M.crossing c')).1 ↔
          (V.crossingPoint c).1 < (V.crossingPoint c').1)) ∧
      h.HasTwinStretch T T' t t' V V' fun p q p' q' => p' = M.point p ∧ q' = M.point q := by
  subst hs hs'
  obtain ⟨M, hM, hlt, hodd, he, hM'⟩ := h.exists_relabelling hT hL hφ htt hclear hslice hslice' V V'
  replace hM : (MovieStep.relabel M).IsSweptOut T t t' V V' := hM
  replace hM' : (MovieStep.relabel (M.switchSet (F.switched V))).IsSweptOut T' t t'
      (h.switching V rfl).drawing (h.switching V' he).drawing := hM'
  have hend : t' ∈ Icc t t' := right_mem_Icc.2 htt.le
  refine ⟨M, he, hlt, F.switched V, rfl, _, he,
    .cons (.nil V) (.relabel M) htt (hslice t' hend) hM,
    .cons (.nil _) (.relabel (M.switchSet (F.switched V))) htt (hslice' t' hend) hM', _, _, ?_, ?_,
    Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel M) htt (hslice t' hend) hM,
    Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htt (hslice' t' hend) hM', ?_, ?_,
    ?_⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · exact Twin.IsTwinMap.id.comp (Twin.isTwinMap_relabel_switchSet M _ _ _ hodd)
  · rw [switchedWrithe, switchedWrithe, he, Finset.sum_map]
    exact Finset.sum_congr rfl fun c _ => by rw [Equiv.coe_toEmbedding, M.isPositive_eq]
  · rintro p q p' q' ⟨rfl, rfl⟩
    exact kept_id_comp (carriesPair_relabel ℤ _ M p q).kept

/-- Where the top is over at both ends, a regular stretch carries the ends of the top along. -/
theorem hasTwinStretch_regular_topEnds (h : F.IsBend β θ d) {a b : ℝ} (hT : F.IsTurnPair a b)
    (hL : L.IsGeneric) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (htt : t < t') (hs : φ t = s)
    (hs' : φ t' = s') (hclear : ∀ τ ∈ Icc t t', F.IsClear fun x => cos (θ (φ τ)) + d (φ τ) x)
    (hslice : ∀ τ ∈ Icc t t', T.IsSliceAt τ (h.stage (φ τ)))
    (hslice' : ∀ τ ∈ Icc t t', T'.IsSliceAt τ (h.neg.stage (φ τ)))
    (V : D.Drawing (h.stage s)) (V' : D'.Drawing (h.stage s')) (hsin : 0 < sin (θ s))
    (hsin' : 0 < sin (θ s')) : h.HasTwinStretch T T' t t' V V' (F.TopEnds V V') := by
  obtain ⟨M, he, hlt, hM⟩ :=
    h.exists_hasTwinStretch_regular hT hL hφ htt hs hs' hclear hslice hslice' V V'
  have hmem : ∀ c ∈ F.switched V, M.crossing c ∈ F.switched V' := fun c hc =>
    he ▸ Finset.mem_map_of_mem _ hc
  have hend : ∀ {e p p'}, F.IsTopEnd V e p → F.IsTopEnd V' e p' → p' = M.point p := by
    intro e p p' hp hp'
    have hq := hp.map (V' := V') M.crossing (fun k => .inr (M.circle k))
      (by rw [he, Finset.map_eq_image, Equiv.coe_toEmbedding])
      (fun c _ => M.isPositive_eq c) fun c hc c₁ hc₁ hle => not_lt.1 fun hgt => hle.not_gt
        ((hT.topTime_lt_iff_of_fst_lt_iff hsin V hsin' V' hc₁ hc (hmem c₁ hc₁) (hmem c hc)
          (hlt c₁ hc₁ c hc) (hlt c hc c₁ hc₁)).1 hgt)
    rw [hT.isTopEnd_unique hsin' V' hp' hq]
    rcases p with x | k <;> rfl
  exact hM.mono fun p q p' q' ⟨hp, hq, hp', hq'⟩ => ⟨hend hp hp', hend hq hq'⟩

variable {W : D.Drawing (h.stage s)} {V' : D'.Drawing (h.stage s')}
  {P : MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram →
    MarkedPoint D'.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}

/-- A step between twins, with a pair of crossings exchanged at the new end, and the renumbering
back make a twin stretch. -/
theorem hasTwinStretch_of_step {U : Finset (Fin D.numCrossings)} (hU : F.switched W = U)
    {U' : Finset (Fin D'.numCrossings)} (hU' : F.switched V' = U') {a b : Fin D'.numCrossings}
    {step : MovieStep D D'}
    {step' : MovieStep (D.switchSet U)
      ((D'.switchSet U').renumber (m := D'.numCrossings) (Equiv.swap a b))}
    (hiso : step.IsIsotopyStep) (hiso' : step'.IsIsotopyStep) (htm : t < m) (hmt : m < t')
    (hslice : ∀ τ ∈ Icc m t', T.IsSliceAt τ (h.stage s'))
    (hslice' : ∀ τ ∈ Icc m t', T'.IsSliceAt τ (h.neg.stage s'))
    (hsw : step.IsSweptOut T t m W V')
    (hsw' : step'.IsSweptOut T' t m (h.switching W hU).drawing
      ((h.switching V' hU').drawing.renumber (m := D'.numCrossings) (Equiv.swap a b)))
    {G : allStates ℤ W.isPlanar_ofLinkDiagram ⟶ allStates ℤ V'.isPlanar_ofLinkDiagram}
    {G' : allStates ℤ (h.switching W hU).drawing.isPlanar_ofLinkDiagram ⟶
      allStates ℤ ((h.switching V' hU').drawing.renumber (m := D'.numCrossings)
        (Equiv.swap a b)).isPlanar_ofLinkDiagram}
    (hG : step.HasMatrix G) (hG' : step'.HasMatrix G')
    (htwin : Twin.IsTwinMap (Twin.switchSet D U (F.oddPlace W))
      (Twin.exchanged D' U' (F.oddPlace V') a b) ℤ G G')
    (hw : F.switchedWrithe V' = F.switchedWrithe W)
    (hc : ∀ p q p' q', P p q p' q' → CarriesPairKept U U' G p q p' q') :
    h.HasTwinStretch T T' t t' W V' P := by
  have hm : m ∈ Icc m t' := left_mem_Icc.2 hmt.le
  have ht' : t' ∈ Icc m t' := right_mem_Icc.2 hmt.le
  let R := (D'.switchSet U').renumberRelabellingBack (m := D'.numCrossings) (Equiv.swap a b)
  have hp : (MovieStep.relabel D'.identityRelabelling).IsSweptOut T m t' V' V' :=
    LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt hmt.le hslice (fun _ => rfl) fun _ => rfl
  have hp' : (MovieStep.relabel R).IsSweptOut T' m t'
      ((h.switching V' hU').drawing.renumber (m := D'.numCrossings) (Equiv.swap a b))
      (h.switching V' hU').drawing :=
    LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt hmt.le hslice' (fun _ => rfl)
      fun _ => rfl
  refine ⟨U, hU, U', hU',
    .cons (.cons (.nil W) step htm (hslice m hm) hsw) (.relabel _) hmt (hslice t' ht') hp,
    .cons (.cons (.nil _) step' htm (hslice' m hm) hsw') (.relabel R) hmt (hslice' t' ht') hp',
    _, _, ?_, ?_,
    (Movie.hasMatrix_nil.cons hG htm (hslice m hm) hsw).cons (MovieStep.hasMatrix_relabel _) hmt
      (hslice t' ht') hp,
    (Movie.hasMatrix_nil.cons hG' htm (hslice' m hm) hsw').cons (MovieStep.hasMatrix_relabel _) hmt
      (hslice' t' ht') hp', ?_, hw, fun p q p' q' e => ?_⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨trivial, hiso⟩, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨trivial, hiso'⟩, trivial⟩
  · refine (Twin.IsTwinMap.id.comp htwin).comp (Twin.isTwinMap_relabel _ _ D'.identityRelabelling R
      (fun c => ((Equiv.swap a b).symm_apply_apply c).symm) (Finset.map_refl (s := U')).symm
      (fun _ _ => rfl) fun p => ?_)
    rw [Twin.point_exchanged]
    rcases p with x | k <;> rfl
  · have hrel := kept_relabel_id (hD := V'.isPlanar_ofLinkDiagram) (arc := U') p' q'
    exact (kept_id_comp (hc p q p' q' e)).comp hrel (eq_zero_id_comp htwin.eq_zero)
      relabel_id_eq_zero

/-- The same with the pair exchanged at the old end. -/
theorem hasTwinStretch_of_step_back {U : Finset (Fin D.numCrossings)} (hU : F.switched W = U)
    {U' : Finset (Fin D'.numCrossings)} (hU' : F.switched V' = U') {a b : Fin D.numCrossings}
    {step : MovieStep D D'}
    {step' : MovieStep ((D.switchSet U).renumber (m := D.numCrossings) (Equiv.swap a b))
      (D'.switchSet U')}
    (hiso : step.IsIsotopyStep) (hiso' : step'.IsIsotopyStep) (htm : t < m) (hmt : m < t')
    (hslice : ∀ τ ∈ Icc t m, T.IsSliceAt τ (h.stage s))
    (hslice' : ∀ τ ∈ Icc t m, T'.IsSliceAt τ (h.neg.stage s))
    (hend : T.IsSliceAt t' (h.stage s')) (hend' : T'.IsSliceAt t' (h.neg.stage s'))
    (hsw : step.IsSweptOut T m t' W V')
    (hsw' : step'.IsSweptOut T' m t'
      ((h.switching W hU).drawing.renumber (m := D.numCrossings) (Equiv.swap a b))
      (h.switching V' hU').drawing)
    {G : allStates ℤ W.isPlanar_ofLinkDiagram ⟶ allStates ℤ V'.isPlanar_ofLinkDiagram}
    {G' : allStates ℤ ((h.switching W hU).drawing.renumber (m := D.numCrossings)
        (Equiv.swap a b)).isPlanar_ofLinkDiagram ⟶
      allStates ℤ (h.switching V' hU').drawing.isPlanar_ofLinkDiagram}
    (hG : step.HasMatrix G) (hG' : step'.HasMatrix G')
    (htwin : Twin.IsTwinMap (Twin.exchanged D U (F.oddPlace W) a b)
      (Twin.switchSet D' U' (F.oddPlace V')) ℤ G G')
    (hw : F.switchedWrithe V' = F.switchedWrithe W)
    (hc : ∀ p q p' q', P p q p' q' → CarriesPairKept U U' G p q p' q') :
    h.HasTwinStretch T T' t t' W V' P := by
  have hm : m ∈ Icc t m := right_mem_Icc.2 htm.le
  let R := (D.switchSet U).renumberRelabelling (m := D.numCrossings) (Equiv.swap a b)
  have hp : (MovieStep.relabel D.identityRelabelling).IsSweptOut T t m W W :=
    LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt htm.le hslice (fun _ => rfl) fun _ => rfl
  have hp' : (MovieStep.relabel R).IsSweptOut T' t m (h.switching W hU).drawing
      ((h.switching W hU).drawing.renumber (m := D.numCrossings) (Equiv.swap a b)) :=
    LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt htm.le hslice'
      (fun c => congrArg (h.switching W hU).drawing.crossingPoint
        ((Equiv.swap a b).symm_apply_apply c)) fun _ => rfl
  refine ⟨U, hU, U', hU',
    .cons (.cons (.nil W) (.relabel _) htm (hslice m hm) hp) step hmt hend hsw,
    .cons (.cons (.nil _) (.relabel R) htm (hslice' m hm) hp') step' hmt hend' hsw', _, _, ?_, ?_,
    (Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htm (hslice m hm) hp).cons hG hmt
      hend hsw,
    (Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htm (hslice' m hm) hp').cons hG' hmt
      hend' hsw', ?_, hw, fun p q p' q' e => ?_⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨trivial, trivial⟩, hiso⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨trivial, trivial⟩, hiso'⟩
  · exact (Twin.IsTwinMap.id.comp (Twin.isTwinMap_relabelled _ R)).comp htwin
  · have hrel := kept_relabel_id (hD := W.isPlanar_ofLinkDiagram) (arc := U) p q
    exact (kept_id_comp hrel).comp (hc p q p' q' e) (eq_zero_id_comp relabel_id_eq_zero)
      htwin.eq_zero

/-- The same with pairs of crossings exchanged at both ends. -/
theorem hasTwinStretch_of_step_both {m' : ℝ} {U : Finset (Fin D.numCrossings)}
    (hU : F.switched W = U) {U' : Finset (Fin D'.numCrossings)} (hU' : F.switched V' = U')
    {a b : Fin D.numCrossings} {a' b' : Fin D'.numCrossings} {step : MovieStep D D'}
    {step' : MovieStep ((D.switchSet U).renumber (m := D.numCrossings) (Equiv.swap a b))
      ((D'.switchSet U').renumber (m := D'.numCrossings) (Equiv.swap a' b'))}
    (hiso : step.IsIsotopyStep) (hiso' : step'.IsIsotopyStep) (htm : t < m) (hmm : m < m')
    (hmt : m' < t') (hslice : ∀ τ ∈ Icc t m, T.IsSliceAt τ (h.stage s))
    (hslice' : ∀ τ ∈ Icc t m, T'.IsSliceAt τ (h.neg.stage s))
    (hend : ∀ τ ∈ Icc m' t', T.IsSliceAt τ (h.stage s'))
    (hend' : ∀ τ ∈ Icc m' t', T'.IsSliceAt τ (h.neg.stage s'))
    (hsw : step.IsSweptOut T m m' W V')
    (hsw' : step'.IsSweptOut T' m m'
      ((h.switching W hU).drawing.renumber (m := D.numCrossings) (Equiv.swap a b))
      ((h.switching V' hU').drawing.renumber (m := D'.numCrossings) (Equiv.swap a' b')))
    {G : allStates ℤ W.isPlanar_ofLinkDiagram ⟶ allStates ℤ V'.isPlanar_ofLinkDiagram}
    {G' : allStates ℤ ((h.switching W hU).drawing.renumber (m := D.numCrossings)
        (Equiv.swap a b)).isPlanar_ofLinkDiagram ⟶
      allStates ℤ ((h.switching V' hU').drawing.renumber (m := D'.numCrossings)
        (Equiv.swap a' b')).isPlanar_ofLinkDiagram}
    (hG : step.HasMatrix G) (hG' : step'.HasMatrix G')
    (htwin : Twin.IsTwinMap (Twin.exchanged D U (F.oddPlace W) a b)
      (Twin.exchanged D' U' (F.oddPlace V') a' b') ℤ G G')
    (hw : F.switchedWrithe V' = F.switchedWrithe W)
    (hc : ∀ p q p' q', P p q p' q' → CarriesPairKept U U' G p q p' q') :
    h.HasTwinStretch T T' t t' W V' P := by
  have hm : m ∈ Icc t m := right_mem_Icc.2 htm.le
  have hm' : m' ∈ Icc m' t' := left_mem_Icc.2 hmt.le
  have ht' : t' ∈ Icc m' t' := right_mem_Icc.2 hmt.le
  let R := (D.switchSet U).renumberRelabelling (m := D.numCrossings) (Equiv.swap a b)
  let R' := (D'.switchSet U').renumberRelabellingBack (m := D'.numCrossings) (Equiv.swap a' b')
  have hp : (MovieStep.relabel D.identityRelabelling).IsSweptOut T t m W W :=
    LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt htm.le hslice (fun _ => rfl) fun _ => rfl
  have hp' : (MovieStep.relabel R).IsSweptOut T' t m (h.switching W hU).drawing
      ((h.switching W hU).drawing.renumber (m := D.numCrossings) (Equiv.swap a b)) :=
    LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt htm.le hslice'
      (fun c => congrArg (h.switching W hU).drawing.crossingPoint
        ((Equiv.swap a b).symm_apply_apply c)) fun _ => rfl
  have hq : (MovieStep.relabel D'.identityRelabelling).IsSweptOut T m' t' V' V' :=
    LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt hmt.le hend (fun _ => rfl) fun _ => rfl
  have hq' : (MovieStep.relabel R').IsSweptOut T' m' t'
      ((h.switching V' hU').drawing.renumber (m := D'.numCrossings) (Equiv.swap a' b'))
      (h.switching V' hU').drawing :=
    LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt hmt.le hend' (fun _ => rfl)
      fun _ => rfl
  refine ⟨U, hU, U', hU',
    .cons (.cons (.cons (.nil W) (.relabel _) htm (hslice m hm) hp) step hmm (hend m' hm') hsw)
      (.relabel _) hmt (hend t' ht') hq,
    .cons (.cons (.cons (.nil _) (.relabel R) htm (hslice' m hm) hp') step' hmm (hend' m' hm')
      hsw') (.relabel R') hmt (hend' t' ht') hq', _, _, ?_, ?_,
    ((Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htm (hslice m hm) hp).cons hG hmm
      (hend m' hm') hsw).cons (MovieStep.hasMatrix_relabel _) hmt (hend t' ht') hq,
    ((Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htm (hslice' m hm) hp').cons hG' hmm
      (hend' m' hm') hsw').cons (MovieStep.hasMatrix_relabel _) hmt (hend' t' ht') hq', ?_, hw,
    fun p q p' q' e => ?_⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨⟨trivial, trivial⟩, hiso⟩, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨⟨trivial, trivial⟩, hiso'⟩, trivial⟩
  · refine ((Twin.IsTwinMap.id.comp (Twin.isTwinMap_relabelled _ R)).comp htwin).comp
      (Twin.isTwinMap_relabel _ _ D'.identityRelabelling R'
        (fun c => ((Equiv.swap a' b').symm_apply_apply c).symm) (Finset.map_refl (s := U')).symm
        (fun _ _ => rfl) fun p => ?_)
    rw [Twin.point_exchanged]
    rcases p with x | k <;> rfl
  · have hrel := kept_relabel_id (hD := W.isPlanar_ofLinkDiagram) (arc := U) p q
    have hrel' := kept_relabel_id (hD := V'.isPlanar_ofLinkDiagram) (arc := U') p' q'
    exact ((kept_id_comp hrel).comp (hc p q p' q' e) (eq_zero_id_comp relabel_id_eq_zero)
      htwin.eq_zero).comp hrel'
      ((Twin.IsTwinMap.id.comp (Twin.isTwinMap_relabelled
        (hE := (h.switching W hU).drawing.isPlanar_ofLinkDiagram) _ R)).comp htwin).eq_zero
      relabel_id_eq_zero

end IsBend

end Link.FarArc

end Canon

end
