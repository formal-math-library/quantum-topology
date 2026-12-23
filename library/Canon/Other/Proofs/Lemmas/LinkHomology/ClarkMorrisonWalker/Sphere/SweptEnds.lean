import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedFirstMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.StretchPieces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.TwinStretch

/-!
# Ends and curls of a sweep

At the ends of a bend to the opposite place nothing is switched and the opposite bends agree, so
the movies of the two bends start and finish with twin relabellings. A curl made off the rest puts
the one crossing of the arc there is, and the opposite bends make the switched curl: a pair of
twin first moves. Curls whose crossings have one sign start at slots of one parity.

## Main results

* `Link.FarArc.IsBend.stage_zero`, `Link.FarArc.IsBend.stage_one`,
  `Link.FarArc.IsBend.stage_neg`;
* `Link.FarArc.numNegative_eq_of_switched_eq_empty`;
* `Link.FarArc.IsBend.exists_movies_switch`, `Link.FarArc.IsBend.exists_movies_switch_back`;
* `Link.FarArc.IsTurnPair.switched_curl`, `Link.FarArc.slot_parity_eq_of_switchedWrithe`;
* `Link.FarArc.IsBend.exists_movies_curl`, `Link.FarArc.IsBend.exists_movies_uncurl`.
-/

noncomputable section

open Set
open scoped ContDiff
open Real (sin cos)

namespace Canon

open LinkHomology CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

namespace LinkDiagram

variable (D : LinkDiagram)

theorem rotateSlots_switchTurn_empty (x : Fin D.numCrossings × Fin 4) :
    D.rotateSlots (D.switchTurn ∅) x = x :=
  D.rotateSlots_of_eq_zero (by simp [switchTurn])

theorem switchPoint_empty (p : MarkedPoint D.toUnorientedDiagram) : D.switchPoint ∅ p = p := by
  rcases p with x | i
  · exact congrArg Sum.inl ((D.rotateSlots (D.switchTurn ∅)).symm_apply_eq.2
      (D.rotateSlots_switchTurn_empty x).symm)
  · rfl

/-- A diagram is relabelled, all numbers kept, as itself with nothing switched. -/
def switchEmptyRelabelling : D.Relabelling (D.switchSet ∅) where
  crossing := Equiv.refl (Fin D.numCrossings)
  circle := Equiv.refl (Fin D.numFreeCircles)
  isPositive_eq (c : Fin D.numCrossings) := by
    show (if c ∈ (∅ : Finset _) then !D.isPositive c else D.isPositive c) = D.isPositive c
    simp
  edge_eq (x : Fin D.numCrossings × Fin 4) := by
    show D.edge x = (D.rotateSlots (D.switchTurn ∅)).symm
      (D.edge (D.rotateSlots (D.switchTurn ∅) x))
    rw [Equiv.eq_symm_apply, D.rotateSlots_switchTurn_empty, D.rotateSlots_switchTurn_empty]

/-- The relabelling back. -/
def switchEmptyRelabellingBack : (D.switchSet ∅).Relabelling D where
  crossing := Equiv.refl (Fin D.numCrossings)
  circle := Equiv.refl (Fin D.numFreeCircles)
  isPositive_eq (c : Fin D.numCrossings) := by
    show D.isPositive c = if c ∈ (∅ : Finset _) then !D.isPositive c else D.isPositive c
    simp
  edge_eq (x : Fin D.numCrossings × Fin 4) := by
    show (D.rotateSlots (D.switchTurn ∅)).symm
      (D.edge (D.rotateSlots (D.switchTurn ∅) x)) = D.edge x
    rw [Equiv.symm_apply_eq, D.rotateSlots_switchTurn_empty, D.rotateSlots_switchTurn_empty]

end LinkDiagram

/-- The matrix of a step is one of the movie of that step alone. -/
theorem LinkHomology.Movie.hasMatrix_single {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}
    {L L' : Link} {D E : LinkDiagram} {a b : ℝ} {V : D.Drawing L} {W : E.Drawing L'}
    {hD : (ofLinkDiagram D).IsPlanar} {hE : (ofLinkDiagram E).IsPlanar} {step : MovieStep D E}
    {G : allStates ℤ hD ⟶ allStates ℤ hE} (hG : step.HasMatrix G) (lt : a < b)
    (hs : T.IsSliceAt b L') (hsw : step.IsSweptOut T a b V W) :
    (Movie.cons (.nil V) step lt hs hsw).HasMatrix G := by
  have := Movie.hasMatrix_nil.cons (hD := hD) hG lt hs hsw
  rwa [Category.id_comp] at this

namespace Link.FarArc

variable {L : Link} {F : L.FarArc} {a b β : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {D E : LinkDiagram}

namespace IsBend

variable (h : F.IsBend β θ d)

include h

/-- A bend starts at the link. -/
theorem stage_zero : h.stage 0 = L := by
  have e : F.bentCurve (θ 0) (d 0) = L.curve := funext fun i => by
    rw [h.angle_of_nonpos 0 le_rfl, h.bend_of_nonpos 0 le_rfl, F.bentCurve_zero,
      F.swungCurve_zero]
  simp only [stage, bentLink, e]

/-- A bend ends at the swung link. -/
theorem stage_one {α : ℝ} (hc : cos β = cos α) (hs : sin β = sin α) :
    h.stage 1 = F.swung α := by
  have e : F.bentCurve (θ 1) (d 1) = fun i => F.swungCurve i α := funext fun i => by
    rw [h.angle_of_one_le 1 le_rfl, h.bend_of_one_le 1 le_rfl, F.bentCurve_zero,
      F.swungCurve_congr hc hs]
  simp only [stage, bentLink, swung, e]

/-- Where the angle is in the plane of projection the opposite bend is the bend. -/
theorem stage_neg {s : ℝ} (hs : sin (θ s) = 0) : h.neg.stage s = h.stage s := by
  have e : F.bentCurve ((-θ) s) (d s) = F.bentCurve (θ s) (d s) := by
    funext i t
    unfold bentCurve
    split_ifs <;> simp [bendPoint, hs]
  simp only [stage, bentLink, e]

end IsBend

/-- A crossing of the rest has the same strands in all drawings of bends, upper and lower ones,
and the same sign. -/
theorem isPositive_eq_of_not_mem_switched {θ θ' : ℝ} {d d' : ℝ → ℝ} {hd : ContDiff ℝ ∞ d}
    {hf : F.Fits θ d} {hd' : ContDiff ℝ ∞ d'} {hf' : F.Fits θ' d'}
    {V : D.Drawing (F.bentLink θ d hd hf)} {V' : E.Drawing (F.bentLink θ' d' hd' hf')}
    {c : Fin D.numCrossings} {c' : Fin E.numCrossings} (hc : c ∉ F.switched V)
    (he : V'.crossingPoint c' = V.crossingPoint c) :
    E.isPositive c' = D.isPositive c := by
  have hno : ∀ β, ¬F.OnArc (L := L) (V.strand (c, β)).1 (V.strand (c, β)).2 := fun β hβ =>
    hc ((F.mem_switched_iff_onArc V).2 ⟨β, hβ⟩)
  have hγ : ∀ β, ∃ γ, V'.strand (c', γ) = V.strand (c, β) := fun β => by
    obtain ⟨γ, hγ₁, n, hn⟩ := V'.exists_strand_of_shadow_eq (i := (V.strand (c, β)).1)
      (s := (V.strand (c, β)).2) (x := c')
      (((F.shadow_bentLink_of_not_onArc (hno β)).trans
        ((F.shadow_bentLink_of_not_onArc (hno β)).symm.trans (V.shadow_strand c β))).trans he.symm)
    exact ⟨γ, Link.param_eq_of_mem_Ico (V'.strand_mem (c', γ)) (V.strand_mem (c, β))
      ⟨hγ₁, n, hn⟩⟩
  choose γ hγ using hγ
  have hne : γ true ≠ γ false := fun e => by
    simpa using V.injective ((hγ true).symm.trans ((congrArg (fun g => V'.strand (c', g)) e).trans
      (hγ false)))
  have hz : ∀ β, (F.bentLink θ' d' hd' hf').curve (V'.strand (c', γ β)).1
      (V'.strand (c', γ β)).2 =
      (F.bentLink θ d hd hf).curve (V.strand (c, β)).1 (V.strand (c, β)).2 := fun β => by
    rw [hγ]
    exact (F.bentCurve_of_not_onArc (hno β)).trans (F.bentCurve_of_not_onArc (hno β)).symm
  have htrue : γ true = true := by
    by_contra hγt
    have ht : γ true = false := by simpa using hγt
    have hf₁ : γ false = true := by simpa [ht] using hne.symm
    have := V'.higher c'
    rw [← hf₁, hz] at this
    conv_lhs at this => rw [← ht, hz]
    exact (V.higher c).not_gt this
  have hfalse : γ false = false := by simpa [htrue] using hne.symm
  have h₁ := htrue ▸ hγ true
  have h₀ := hfalse ▸ hγ false
  rw [Bool.eq_iff_iff, V'.positive, V.positive, h₁, h₀,
    F.deriv_shadow_bentLink_of_not_onArc (hno true),
    F.deriv_shadow_bentLink_of_not_onArc (hno false),
    F.deriv_shadow_bentLink_of_not_onArc (hno true),
    F.deriv_shadow_bentLink_of_not_onArc (hno false)]

/-- Drawings of bends in which nothing is switched have as many negative crossings. -/
theorem numNegative_eq_of_switched_eq_empty {θ θ' : ℝ} {d d' : ℝ → ℝ} {hd : ContDiff ℝ ∞ d}
    {hf : F.Fits θ d} {hd' : ContDiff ℝ ∞ d'} {hf' : F.Fits θ' d'}
    {V : D.Drawing (F.bentLink θ d hd hf)} {V' : E.Drawing (F.bentLink θ' d' hd' hf')}
    (hV : F.switched V = ∅) (hV' : F.switched V' = ∅) :
    (ofLinkDiagram E).numNegative = (ofLinkDiagram D).numNegative := by
  have hrest : ∀ {G : LinkDiagram} {θ : ℝ} {d : ℝ → ℝ} {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d}
      (W : G.Drawing (F.bentLink θ d hd hf)), F.switched W = ∅ →
      ∀ c, W.crossingPoint c ∈ F.restCrossings := fun W hW c => by
    by_contra hc
    exact Finset.notMem_empty c (hW ▸ (F.mem_switched W).2 hc)
  choose e he using fun c => F.exists_crossingPoint_eq V' (hrest V hV c)
  have hinj : Function.Injective e := fun c c' hcc =>
    V.crossingPoint_injective (by rw [← he, ← he, hcc])
  have hsurj : Function.Surjective e := fun c' => by
    obtain ⟨c, hc⟩ := F.exists_crossingPoint_eq V (hrest V' hV' c')
    exact ⟨c, V'.crossingPoint_injective ((he c).trans hc)⟩
  refine (Finset.card_equiv (Equiv.ofBijective e ⟨hinj, hsurj⟩) fun c => ?_).symm
  show c ∈ Finset.univ.filter (fun x : Fin D.numCrossings => D.isPositive x = false) ↔
    e c ∈ Finset.univ.filter (fun x : Fin E.numCrossings => E.isPositive x = false)
  simp [isPositive_eq_of_not_mem_switched (V := V) (V' := V') (hV ▸ Finset.notMem_empty c) (he c)]
  exact fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)

/-- A curl at a turn adds its crossing to the switched ones. -/
theorem IsTurnPair.switched_curl (hT : F.IsTurnPair a b) {K : Link} {V : D.Drawing K}
    {θ : ℝ} {d : ℝ → ℝ} {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d}
    {V' : E.Drawing (F.bentLink θ d hd hf)} {U : Set (ℝ × ℝ)} {M : ReidemeisterOneData D E}
    (hM : (ReidemeisterMove.one M).IsDrawnOver V V' U) {t : ℝ} (hcurl : F.CurlsAt a b t V' M) :
    F.switched V' = insert M.crossing ((F.switched V).image M.old) := by
  obtain ⟨⟨hold, -, -, -, -⟩, -⟩ := hM
  ext z
  rcases M.eq_crossing_or_exists_old z with rfl | ⟨c, rfl⟩
  · simpa using (hT.isTopCrossing_iff V').1 hcurl.1
  · rw [F.mem_switched_congr V V' (hold c (Finset.notMem_empty c)).2.2]
    have hinj : Function.Injective M.old := M.isErasure.1
    simp [(M.old_lt_crossing c).ne, hinj.eq_iff]

/-- Curls that are the only switched crossings, of one sum of signs, start at slots of one
parity. -/
theorem slot_parity_eq_of_switchedWrithe {G H : LinkDiagram} {K K' : Link}
    {V' : E.Drawing K} {W' : G.Drawing K'} {M : ReidemeisterOneData D E}
    {N : ReidemeisterOneData H G} (hV' : F.switched V' = {M.crossing})
    (hW' : F.switched W' = {N.crossing}) (hw : F.switchedWrithe W' = F.switchedWrithe V') :
    (N.s : ℕ) % 2 = (M.s : ℕ) % 2 := by
  have eM : E.isPositive M.crossing = decide ((M.s : ℕ) % 2 = 0) :=
    LinkDiagram.isPositive_of_isKink M.isKink
  have eN : G.isPositive N.crossing = decide ((N.s : ℕ) % 2 = 0) :=
    LinkDiagram.isPositive_of_isKink N.isKink
  rw [switchedWrithe, switchedWrithe, hV', hW', Finset.sum_singleton, Finset.sum_singleton,
    eM, eN] at hw
  by_cases hm : (M.s : ℕ) % 2 = 0 <;> by_cases hn : (N.s : ℕ) % 2 = 0
  · omega
  · simp [hm, hn] at hw
  · simp [hm, hn] at hw
  · omega

namespace IsBend

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {t t' : ℝ}


/-- Where one surface rests, drawings of it at the same places are joined by an isotopy. -/
theorem isSweptOut_relabel_of_eq {K K' : Link} (e : K' = K) (htt : t ≤ t')
    (hslice : ∀ τ ∈ Icc t t', T.IsSliceAt τ K) {V : D.Drawing K} {V' : E.Drawing K'}
    {M : D.Relabelling E} (hc : ∀ c, V'.crossingPoint (M.crossing c) = V.crossingPoint c)
    (hk : ∀ k, ((V'.freeCircle (M.circle k)).1 : ℕ) = (V.freeCircle k).1) :
    (MovieStep.relabel M).IsSweptOut T t t' V V' := by
  subst e
  exact LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt htt hslice hc fun k => Fin.ext (hk k)

variable (h : F.IsBend β θ d) {s s' : ℝ}

/-- Where nothing is switched and the opposite bends agree, twin movies lead to the switched
drawing. -/
theorem exists_movies_switch (V : D.Drawing (h.stage s)) (hV : F.switched V = ∅)
    (hsin : sin (θ s) = 0) (htt : t < t') (hslice : ∀ τ ∈ Icc t t', T.IsSliceAt τ (h.stage s))
    (hslice' : ∀ τ ∈ Icc t t', T'.IsSliceAt τ (h.stage s)) :
    ∃ (J : Movie T t V t' V) (J' : Movie T' t V t' (h.switching V hV).drawing)
      (G : allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ V.isPlanar_ofLinkDiagram)
      (G' : allStates ℤ V.isPlanar_ofLinkDiagram ⟶
        allStates ℤ (h.switching V hV).drawing.isPlanar_ofLinkDiagram),
      J.HasNoMorseStep ∧ J'.HasNoMorseStep ∧ J.HasMatrix G ∧ J'.HasMatrix G' ∧
        Twin.IsTwinMap (Twin.refl D) (Twin.switchSet D ∅ (F.oddPlace V)) ℤ G G' := by
  have ht' : t' ∈ Icc t t' := right_mem_Icc.2 htt.le
  have hp : (MovieStep.relabel D.identityRelabelling).IsSweptOut T t t' V V :=
    LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt htt.le hslice (fun _ => rfl) fun _ => rfl
  have hp' : (MovieStep.relabel D.switchEmptyRelabelling).IsSweptOut T' t t' V
      (h.switching V hV).drawing :=
    isSweptOut_relabel_of_eq (h.stage_neg hsin) htt.le hslice'
      (fun c => (h.switching V hV).crossingPoint_drawing c) fun _ => rfl
  have hs' : T'.IsSliceAt t' (h.neg.stage s) := (h.stage_neg hsin).symm ▸ hslice' t' ht'
  refine ⟨.cons (.nil V) (.relabel _) htt (hslice t' ht') hp,
    .cons (.nil V) (.relabel _) htt hs' hp', _, _, ?_, ?_,
    Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htt (hslice t' ht') hp,
    Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htt hs' hp', ?_⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · refine Twin.IsTwinMap.id.comp (Twin.isTwinMap_relabel _ _ D.identityRelabelling
      D.switchEmptyRelabelling (fun _ => rfl) rfl (fun c hc => absurd hc (Finset.notMem_empty c))
      fun p => ?_)
    show D.switchPoint ∅ (D.identityRelabelling.point p) = _
    rw [D.switchPoint_empty]
    rcases p with x | k <;> rfl

/-- The same from the switched drawing back. -/
theorem exists_movies_switch_back (V : D.Drawing (h.stage s)) (hV : F.switched V = ∅)
    (hsin : sin (θ s) = 0) (htt : t < t') (hslice : ∀ τ ∈ Icc t t', T.IsSliceAt τ (h.stage s))
    (hslice' : ∀ τ ∈ Icc t t', T'.IsSliceAt τ (h.stage s)) :
    ∃ (J : Movie T t V t' V) (J' : Movie T' t (h.switching V hV).drawing t' V)
      (G : allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ V.isPlanar_ofLinkDiagram)
      (G' : allStates ℤ (h.switching V hV).drawing.isPlanar_ofLinkDiagram ⟶
        allStates ℤ V.isPlanar_ofLinkDiagram),
      J.HasNoMorseStep ∧ J'.HasNoMorseStep ∧ J.HasMatrix G ∧ J'.HasMatrix G' ∧
        Twin.IsTwinMap (Twin.switchSet D ∅ (F.oddPlace V)) (Twin.refl D) ℤ G G' := by
  have ht' : t' ∈ Icc t t' := right_mem_Icc.2 htt.le
  have hp : (MovieStep.relabel D.identityRelabelling).IsSweptOut T t t' V V :=
    LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt htt.le hslice (fun _ => rfl) fun _ => rfl
  have hp' : (MovieStep.relabel D.switchEmptyRelabellingBack).IsSweptOut T' t t'
      (h.switching V hV).drawing V :=
    isSweptOut_relabel_of_eq (h.stage_neg hsin).symm htt.le
      (fun τ hτ => (h.stage_neg hsin).symm ▸ hslice' τ hτ)
      (fun c => ((h.switching V hV).crossingPoint_drawing c).symm) fun _ => rfl
  refine ⟨.cons (.nil V) (.relabel _) htt (hslice t' ht') hp,
    .cons (.nil _) (.relabel _) htt (hslice' t' ht') hp', _, _, ?_, ?_,
    Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htt (hslice t' ht') hp,
    Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htt (hslice' t' ht') hp', ?_⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · refine Twin.IsTwinMap.id.comp (Twin.isTwinMap_relabel _ _ D.identityRelabelling
      D.switchEmptyRelabellingBack (fun _ => rfl) rfl
      (fun c hc => absurd hc (Finset.notMem_empty c)) fun p => ?_)
    show D.identityRelabelling.point p = _
    rw [show (Twin.switchSet D ∅ (F.oddPlace V)).point p = D.switchPoint ∅ p from rfl]
    rw [D.switchPoint_empty]
    rcases p with x | k <;> rfl

/-- Switched drawings of the two sides of a drawn curl draw the switched curl. -/
theorem isDrawnOver_switchSet_curl {V : D.Drawing (h.stage s)} {V' : E.Drawing (h.stage s')}
    {M : ReidemeisterOneData D E} {O : Set (ℝ × ℝ)}
    (hM : (ReidemeisterMove.one M).IsDrawnOver V V' O) (hV : F.switched V = ∅)
    (hV' : F.switched V' = insert M.crossing ((∅ : Finset (Fin D.numCrossings)).image M.old))
    (hd : F.DiffersOver (θ s) (θ s') (d s) (d s') O) :
    (ReidemeisterMove.one (M.switchSet ∅)).IsDrawnOver (h.switching V hV).drawing
      (h.switching V' hV').drawing O :=
  M.isDrawnOver_switchSet ∅ hM _ _ hd.neg.image_eq.symm fun _ _ hp he =>
    hd.curve_neg_eq (h.fits s) hp he

variable {φ : ℝ → ℝ} (hφ : Continuous φ) (htt : t < t') (hs : φ t = s) (hs' : φ t' = s')
  (hslice : ∀ τ ∈ Icc t t', T.IsSliceAt τ (h.stage (φ τ)))
  (hslice' : ∀ τ ∈ Icc t t', T'.IsSliceAt τ (h.neg.stage (φ τ))) {q : ℝ × ℝ} {r : ℝ}
  (hU : ∀ τ ∈ Icc t t', F.DiffersOver (θ s) (θ (φ τ)) (d s) (d (φ τ)) (openRoundDisc q r))
  (hout : ∀ i, ∃ u, (h.stage s).shadow i u ∉ closure (openRoundDisc q r))
  {V : D.Drawing (h.stage s)} {V' : E.Drawing (h.stage s')}

include hφ htt hs hs' hslice hslice' hU hout

/-- Over the disc the surfaces of the two bends are local isotopies. -/
theorem isLocalIsotopyPiece_pair :
    T.IsLocalIsotopyPiece t t' (h.stage s) (h.stage s') (openRoundDisc q r) ∧
      T'.IsLocalIsotopyPiece t t' (h.neg.stage s) (h.neg.stage s') (openRoundDisc q r) := by
  subst hs hs'
  exact ⟨h.isLocalIsotopyPiece hφ htt.le hslice hU hout,
    h.neg.isLocalIsotopyPiece hφ htt.le hslice' (fun τ hτ => (hU τ hτ).neg) fun i =>
      (hout i).imp fun u hu e => hu ((congrArg (· ∈ _)
        (F.shadow_bentCurve_neg (θ (φ t)) (d (φ t)) i u)).mp e)⟩

/-- **A curl over the disc is a pair of twin first moves.** -/
theorem exists_movies_curl {M : ReidemeisterOneData D E}
    (hM : (ReidemeisterMove.one M).IsDrawnOver V V' (openRoundDisc q r)) (hV : F.switched V = ∅)
    (hV' : F.switched V' = insert M.crossing ((∅ : Finset (Fin D.numCrossings)).image M.old)) :
    ∃ (J : Movie T t V t' V')
      (J' : Movie T' t (h.switching V hV).drawing t' (h.switching V' hV').drawing),
      J.HasNoMorseStep ∧ J'.HasNoMorseStep ∧
      J.HasMatrix (M.formalEntry ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram :
        allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ V'.isPlanar_ofLinkDiagram) ∧
      J'.HasMatrix ((M.switchSet ∅).formalEntry ℤ
          (h.switching V hV).drawing.isPlanar_ofLinkDiagram
          (h.switching V' hV').drawing.isPlanar_ofLinkDiagram :
        allStates ℤ (h.switching V hV).drawing.isPlanar_ofLinkDiagram ⟶
          allStates ℤ (h.switching V' hV').drawing.isPlanar_ofLinkDiagram) ∧
      Twin.IsOneStep (Twin.switchSet D ∅ (F.oddPlace V))
        (Twin.switchSet E (insert M.crossing ((∅ : Finset _).image M.old)) (F.oddPlace V')) M
        (M.switchSet ∅) := by
  have ht' : t' ∈ Icc t t' := right_mem_Icc.2 htt.le
  obtain ⟨hT₁, hT₂⟩ := h.isLocalIsotopyPiece_pair hφ htt hs hs' hslice hslice' hU hout
  have hd : F.DiffersOver (θ s) (θ s') (d s) (d s') (openRoundDisc q r) := hs' ▸ hU t' ht'
  have hp : (MovieStep.move (.one M)).IsSweptOut T t t' V V' := ⟨q, r, hT₁, hM⟩
  have hp' : (MovieStep.move (.one (M.switchSet ∅))).IsSweptOut T' t t'
      (h.switching V hV).drawing (h.switching V' hV').drawing :=
    ⟨q, r, hT₂, h.isDrawnOver_switchSet_curl hM hV hV' hd⟩
  have e : T.IsSliceAt t' (h.stage s') := hs' ▸ hslice t' ht'
  have e' : T'.IsSliceAt t' (h.neg.stage s') := hs' ▸ hslice' t' ht'
  refine ⟨.cons (.nil V) (.move (.one M)) htt e hp,
    .cons (.nil _) (.move (.one (M.switchSet ∅))) htt e' hp', ?_, ?_, ?_, ?_,
    M.isOneStep_switchSet ∅ _ _ fun c hc => absurd hc (Finset.notMem_empty c)⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · exact Movie.hasMatrix_single (M.hasMatrix_move V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram) htt e hp
  · exact Movie.hasMatrix_single ((M.switchSet ∅).hasMatrix_move
      (h.switching V hV).drawing.isPlanar_ofLinkDiagram
      (h.switching V' hV').drawing.isPlanar_ofLinkDiagram) htt e' hp'

/-- **A curl undone over the disc is a pair of twin inverse first moves.** -/
theorem exists_movies_uncurl {M : ReidemeisterOneData E D}
    (hM : (ReidemeisterMove.one M).IsDrawnOver V' V (openRoundDisc q r)) (hV' : F.switched V' = ∅)
    (hV : F.switched V = insert M.crossing ((∅ : Finset (Fin E.numCrossings)).image M.old)) :
    ∃ (J : Movie T t V t' V')
      (J' : Movie T' t (h.switching V hV).drawing t' (h.switching V' hV').drawing),
      J.HasNoMorseStep ∧ J'.HasNoMorseStep ∧
      J.HasMatrix (M.retractEntry ℤ V'.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram :
        allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ V'.isPlanar_ofLinkDiagram) ∧
      J'.HasMatrix ((M.switchSet ∅).retractEntry ℤ
          (h.switching V' hV').drawing.isPlanar_ofLinkDiagram
          (h.switching V hV).drawing.isPlanar_ofLinkDiagram :
        allStates ℤ (h.switching V hV).drawing.isPlanar_ofLinkDiagram ⟶
          allStates ℤ (h.switching V' hV').drawing.isPlanar_ofLinkDiagram) ∧
      Twin.IsOneStep (Twin.switchSet E ∅ (F.oddPlace V'))
        (Twin.switchSet D (insert M.crossing ((∅ : Finset _).image M.old)) (F.oddPlace V)) M
        (M.switchSet ∅) := by
  have ht' : t' ∈ Icc t t' := right_mem_Icc.2 htt.le
  obtain ⟨hT₁, hT₂⟩ := h.isLocalIsotopyPiece_pair hφ htt hs hs' hslice hslice' hU hout
  have hd : F.DiffersOver (θ s) (θ s') (d s) (d s') (openRoundDisc q r) := hs' ▸ hU t' ht'
  have hp : (MovieStep.unmove (.one M)).IsSweptOut T t t' V V' := ⟨q, r, hT₁, hM⟩
  have hp' : (MovieStep.unmove (.one (M.switchSet ∅))).IsSweptOut T' t t'
      (h.switching V hV).drawing (h.switching V' hV').drawing :=
    ⟨q, r, hT₂, h.isDrawnOver_switchSet_curl hM hV' hV hd.symm⟩
  have e : T.IsSliceAt t' (h.stage s') := hs' ▸ hslice t' ht'
  have e' : T'.IsSliceAt t' (h.neg.stage s') := hs' ▸ hslice' t' ht'
  refine ⟨.cons (.nil V) (.unmove (.one M)) htt e hp,
    .cons (.nil _) (.unmove (.one (M.switchSet ∅))) htt e' hp', ?_, ?_, ?_, ?_,
    M.isOneStep_switchSet ∅ _ _ fun c hc => absurd hc (Finset.notMem_empty c)⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨trivial, trivial⟩
  · exact Movie.hasMatrix_single (M.hasMatrix_unmove V'.isPlanar_ofLinkDiagram
      V.isPlanar_ofLinkDiagram) htt e hp
  · exact Movie.hasMatrix_single ((M.switchSet ∅).hasMatrix_unmove
      (h.switching V' hV').drawing.isPlanar_ofLinkDiagram
      (h.switching V hV).drawing.isPlanar_ofLinkDiagram) htt e' hp'

end IsBend

end Link.FarArc

end Canon

end
