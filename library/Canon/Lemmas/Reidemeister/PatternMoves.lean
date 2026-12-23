/-
Changes of the crossing pattern of a polygonal configuration are Reidemeister moves of its
diagram that keep track of the components.
-/
import Canon.Lemmas.Diagram.PlanarChain
import Canon.Lemmas.Reidemeister.GaussOriented
import Canon.Lemmas.Reidemeister.LabelledReadOff
import Canon.Lemmas.Reidemeister.PatternCode
import Canon.Lemmas.Reidemeister.PatternFold
import Canon.Lemmas.Reidemeister.PatternMigrate
import Canon.Lemmas.Reidemeister.PatternPoke
import Canon.Lemmas.Reidemeister.PatternTriple
import Canon.Lemmas.Reidemeister.PolygonPlanar
import Canon.Lemmas.Reidemeister.ReadOffIso
import Canon.Lemmas.Reidemeister.RegularStability

/-!
# From changes of the pattern to Reidemeister moves

The diagram of a family of closed polygons in regular position is recorded by signed Gauss data
read off its curves (`Reidemeister.GaussReadOff`), and these data give an oriented diagram code
once the crossings are numbered.  The code is planar, and it depends on the numbering only up to
a relabelling that carries the directions.

## Polygons with equivalent labelled diagrams

The relation `Reidemeister.LabelledEquivalent I v w` between two families of polygons says that
all labelled codes read off `v` and all those read off `w`, the passages labelled by their
polygons, are joined by moves through labelled codes with the property `I`
(`Reidemeister.LabelledChain`).  With no property required the diagram codes are related by
relabellings and oriented Reidemeister moves through planar codes
(`Reidemeister.LabelledChain.planarChain`).

* `Reidemeister.Regular.exists_gaussReadOff_fin`: an embedded family of polygons in regular
  position has Gauss data with numbered crossings.
* `Reidemeister.HoldsOnReadOffs`: a property of all labelled codes read off a family.
* `Reidemeister.GaussReadOff.labelledChain_polyCurve`: two codes read off the same family differ
  by a relabelling.
* `Reidemeister.labelledEquivalent_of_exists`: it suffices to relate one pair of codes.
* `Reidemeister.LabelledEquivalent.symm`, `Reidemeister.LabelledEquivalent.trans`: the relation is
  symmetric, and transitive through a family with Gauss data.

## The code of a configuration in regular position

For an embedded family of closed polygons in regular position, the crossing pattern of the
configuration (`Reidemeister.pattern`) is valid, and the signed Gauss data read off the curves of
the polygons form a code of this pattern in the sense of `Reidemeister.PatternCode`.  This links
the combinatorial statements about codes of patterns with the diagrams read off polygons.

* `Reidemeister.Regular.isValid_pattern`: the pattern of a regular configuration is valid.
* `Reidemeister.Regular.exists_patternCode`: Gauss data with numbered crossings are read off the
  polygons whose code is a code of the pattern, the crossings being placed by the crossing
  parameters.

## Elementary changes of the pattern

Let two embedded families of closed polygons in regular position have crossing patterns that
differ by one of the elementary changes of `Canon.Lemmas.Reidemeister.Pattern`, and let a property
kept by triangle moves hold for the codes read off them.  Then their labelled diagrams are
equivalent:

* `Reidemeister.labelledEquivalent_of_agree`: patterns with the same data give the same diagram;
* `Reidemeister.labelledEquivalent_of_tripleFlip`: a triple flip is a third Reidemeister move;
* `Reidemeister.labelledEquivalent_of_migrate`: a crossing that migrates round a corner does not
  change the diagram;
* `Reidemeister.labelledEquivalent_of_poke`: a corner pushed across an edge is a second
  Reidemeister move;
* `Reidemeister.labelledEquivalent_of_fold`, `Reidemeister.labelledEquivalent_of_foldBack`: an
  edge folded across a neighbouring edge is a first Reidemeister move, after third moves which
  clear the loop (`Reidemeister.GaussCode.IsThreadedKink.labelledChain`).
-/

open Set

namespace Reidemeister

open Diagram

/-! ### Polygons with equivalent diagrams -/

section Equivalent

variable {κ : Type*} {m : ℕ}

/-- An embedded family of closed polygons in regular position has signed Gauss data whose
crossings are numbered. -/
theorem Regular.exists_gaussReadOff_fin [Finite κ] [NeZero m]
    {v : κ × ZMod m → EuclideanSpace ℝ (Fin 3)} (hv : Regular (cyclicNext κ m) v)
    (hemb : IsEmbedded (cyclicNext κ m) v) :
    ∃ (c : ℕ) (pt : Fin c → Bool → κ × ℝ) (sgn : Fin c → Bool)
      (nxt : Fin c × Bool → Fin c × Bool) (loops : ℕ),
      GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops := by
  obtain ⟨sgn, nxt, loops, h, -⟩ := hv.exists_gaussReadOff hemb
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin {p : (κ × ZMod m) × (κ × ZMod m) //
      Cross (cyclicNext κ m) v p.1 p.2 ∧ IsOver (cyclicNext κ m) v p.1 p.2}
  exact ⟨c, _, _, _, loops, h.relabel e⟩

variable {u v w : κ × ZMod m → EuclideanSpace ℝ (Fin 3)}

/-- The property `I` holds for every labelled code read off the curves of the family `v`. -/
def HoldsOnReadOffs (I : LabelledCode κ → Prop) (v : κ × ZMod m → EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  ∀ ⦃c : ℕ⦄ ⦃pt : Fin c → Bool → κ × ℝ⦄ ⦃sgn : Fin c → Bool⦄
    ⦃nxt : Fin c × Bool → Fin c × Bool⦄ ⦃loops : ℕ⦄
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops) [h.toGaussCode.Planar],
    I h.labelledCode

/-- The labelled diagrams of two families of closed polygons are equivalent: the labelled codes of
any signed Gauss data with numbered crossings and planar codes read off the curves of the first
family and of the second family are joined by moves through codes with the property `I`. -/
def LabelledEquivalent (I : LabelledCode κ → Prop)
    (v w : κ × ZMod m → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ ⦃c c' : ℕ⦄ ⦃pt : Fin c → Bool → κ × ℝ⦄ ⦃sgn : Fin c → Bool⦄
    ⦃nxt : Fin c × Bool → Fin c × Bool⦄ ⦃loops : ℕ⦄ ⦃pt' : Fin c' → Bool → κ × ℝ⦄
    ⦃sgn' : Fin c' → Bool⦄ ⦃nxt' : Fin c' × Bool → Fin c' × Bool⦄ ⦃loops' : ℕ⦄
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    (h' : GaussReadOff (fun _ => (m : ℝ)) (polyCurve w) pt' sgn' nxt' loops')
    [h.toGaussCode.Planar] [h'.toGaussCode.Planar],
    LabelledChain I h.labelledCode h'.labelledCode

variable {I : LabelledCode κ → Prop}

/-- Two sets of Gauss data with planar codes read off the same family of closed polygons give
labelled codes that differ by a relabelling. -/
theorem GaussReadOff.labelledChain_polyCurve {c c' : ℕ}
    {pt : Fin c → Bool → κ × ℝ} {sgn : Fin c → Bool} {nxt : Fin c × Bool → Fin c × Bool}
    {loops : ℕ} {pt' : Fin c' → Bool → κ × ℝ} {sgn' : Fin c' → Bool}
    {nxt' : Fin c' × Bool → Fin c' × Bool} {loops' : ℕ}
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    (h' : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt' sgn' nxt' loops')
    [h.toGaussCode.Planar] [h'.toGaussCode.Planar] (hI : HoldsOnReadOffs I v) :
    LabelledChain I h.labelledCode h'.labelledCode := by
  obtain ⟨e, he, hs, hn, hl⟩ := h.exists_equiv (fun i => periodic_polyCurve v i) h'
  exact Relation.EqvGen.rel _ _ ⟨hI h, hI h', LabelledMove.of_map e
    (GaussCode.eq_map_of_forall e hn hs hl) fun x b => (he x b).1.symm⟩

/-- The labelled diagrams of two families of closed polygons are equivalent as soon as one code
read off the first family is joined to one read off the second family. -/
theorem labelledEquivalent_of_exists (hv : HoldsOnReadOffs I v) (hw : HoldsOnReadOffs I w)
    {c c' : ℕ} {pt : Fin c → Bool → κ × ℝ} {sgn : Fin c → Bool}
    {nxt : Fin c × Bool → Fin c × Bool} {loops : ℕ} {pt' : Fin c' → Bool → κ × ℝ}
    {sgn' : Fin c' → Bool} {nxt' : Fin c' × Bool → Fin c' × Bool} {loops' : ℕ}
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    (h' : GaussReadOff (fun _ => (m : ℝ)) (polyCurve w) pt' sgn' nxt' loops')
    [h.toGaussCode.Planar] [h'.toGaussCode.Planar]
    (hr : LabelledChain I h.labelledCode h'.labelledCode) :
    LabelledEquivalent I v w := fun _ _ _ _ _ _ _ _ _ _ k k' =>
  (LabelledChain.equivalence I).trans (k.labelledChain_polyCurve h hv)
    ((LabelledChain.equivalence I).trans hr (h'.labelledChain_polyCurve k' hw))

/-- The labelled diagram of a family of closed polygons is equivalent to itself. -/
theorem LabelledEquivalent.refl (hv : HoldsOnReadOffs I v) : LabelledEquivalent I v v :=
  fun _ _ _ _ _ _ _ _ _ _ k k' => k.labelledChain_polyCurve k' hv

/-- Equivalence of the labelled diagrams of two families of closed polygons is symmetric. -/
theorem LabelledEquivalent.symm (h : LabelledEquivalent I v w) : LabelledEquivalent I w v :=
  fun _ _ _ _ _ _ _ _ _ _ k k' => (LabelledChain.equivalence I).symm (h k' k)

/-- Equivalence of the labelled diagrams of families of closed polygons is transitive through a
family off which Gauss data with numbered crossings and a planar code are read. -/
theorem LabelledEquivalent.trans {c : ℕ} {pt : Fin c → Bool → κ × ℝ} {sgn : Fin c → Bool}
    {nxt : Fin c × Bool → Fin c × Bool} {loops : ℕ}
    (hv : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops) [hv.toGaussCode.Planar]
    (h : LabelledEquivalent I u v) (h' : LabelledEquivalent I v w) : LabelledEquivalent I u w :=
  fun _ _ _ _ _ _ _ _ _ _ k k' => (LabelledChain.equivalence I).trans (h k hv) (h' hv k')

/-- Equivalence of the labelled diagrams of families of closed polygons is transitive through an
embedded family in regular position. -/
theorem LabelledEquivalent.trans_of_regular [Finite κ] [NeZero m]
    (hv : Regular (cyclicNext κ m) v) (hemb : IsEmbedded (cyclicNext κ m) v)
    (h : LabelledEquivalent I u v) (h' : LabelledEquivalent I v w) : LabelledEquivalent I u w := by
  obtain ⟨c, pt, sgn, nxt, loops, hr⟩ := hv.exists_gaussReadOff_fin hemb
  have := hr.planar_of_regular hv
  exact h.trans hr h'

end Equivalent

/-! ### The code of a configuration in regular position -/

section Code

variable {ι : Type*} {next : ι → ι}

/-- **The pattern of a configuration in regular position is valid.** -/
theorem Regular.isValid_pattern {v : ι → EuclideanSpace ℝ (Fin 3)} (hv : Regular next v)
    (hemb : IsEmbedded next v) : (pattern next v).IsValid next where
  cross_symm _ _ h := Cross.symm h
  cross_irrefl a h := h.1 (hdet_self _)
  not_cross_next a h := not_crosses_next (π := shadowL) v a (cross_iff_crosses.1 h)
  over_iff a b h := by
    have hne : gap shadowL heightL next v a b ≠ 0 :=
      (cross_iff_crosses.1 h).gap_ne_zero (fun _ _ => eq_of_shadowL_eq_of_heightL_eq) hemb
    change IsOver next v b a ↔ ¬ IsOver next v a b
    rw [isOver_iff_gap_pos, isOver_iff_gap_pos, gap_swap]
    constructor
    · intro h1 h2
      linarith
    · intro h1
      rcases lt_or_gt_of_ne hne with h2 | h2
      · linarith
      · exact absurd h2 h1
  left_iff a b h := by
    change IsLeft next v b a ↔ ¬ IsLeft next v a b
    have hne := h.1
    rw [IsLeft, IsLeft, hdet_swap]
    constructor
    · intro h1 h2
      linarith
    · intro h1
      rcases lt_or_gt_of_ne hne with h2 | h2
      · linarith
      · exact absurd h2 h1
  before_irrefl a b := lt_irrefl _
  before_trans a b c d _ _ _ h1 h2 := lt_trans h1 h2
  before_total a b c hb hc hbc := by
    have hne := (regular_iff_projRegular.1 hv).2 a b c (cross_iff_crosses.1 hb)
      (cross_iff_crosses.1 hc) hbc
    rw [← crossParam_eq_xParam, ← crossParam_eq_xParam] at hne
    exact lt_or_gt_of_ne hne

variable {κ : Type*} {m : ℕ}

/-- **The code of a configuration in regular position.**  Off the curves of an embedded family of
closed polygons in regular position, signed Gauss data with numbered crossings are read whose
code is a code of the crossing pattern of the configuration, with the crossings placed along the
edges by the crossing parameters, and every passage lies on the polygon of its edge. -/
theorem Regular.exists_patternCode [Finite κ] [NeZero m]
    {v : κ × ZMod m → EuclideanSpace ℝ (Fin 3)} (hv : Regular (cyclicNext κ m) v)
    (hemb : IsEmbedded (cyclicNext κ m) v) :
    ∃ (c : ℕ) (pt : Fin c → Bool → κ × ℝ) (sgn : Fin c → Bool)
      (nxt : Fin c × Bool → Fin c × Bool) (loops : ℕ)
      (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
      (edge : Fin c → Bool → κ × ZMod m),
      (∀ x b, (pt x b).1 = (edge x b).1) ∧
      PatternCode (pattern (cyclicNext κ m) v) (crossParam (cyclicNext κ m) v) h.toGaussCode
        edge := by
  obtain ⟨sgn, nxt, loops, h, hsgn⟩ := hv.exists_gaussReadOff hemb
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin {p : (κ × ZMod m) × (κ × ZMod m) //
      Cross (cyclicNext κ m) v p.1 p.2 ∧ IsOver (cyclicNext κ m) v p.1 p.2}
  have hpt : ∀ (x : Fin c) (b : Bool), crossingPt v (e.symm x) b =
      visitPos (crossParam (cyclicNext κ m) v)
        (bif b then (e.symm x).1.1 else (e.symm x).1.2)
        (bif !b then (e.symm x).1.1 else (e.symm x).1.2) := by
    intro x b
    cases b <;> rfl
  refine ⟨c, _, _, _, loops, h.relabel e,
    fun x b => bif b then (e.symm x).1.1 else (e.symm x).1.2, fun x b => by rw [hpt]; rfl, ?_⟩
  refine ⟨fun x => (e.symm x).2.1, fun x => (e.symm x).2.2, fun a b hab hov => ?_,
    fun x y h1 h2 => ?_, fun a b hab => hab.2.1, fun a b d _ _ => Iff.rfl, fun x => ?_,
    fun q => ?_, ?_⟩
  · exact ⟨e ⟨(a, b), hab, hov⟩, by simp, by simp⟩
  · have h3 : e.symm x = e.symm y := Subtype.ext (Prod.ext h1 h2)
    exact e.symm.injective h3
  · exact hsgn (e.symm x)
  · have hn := (h.relabel e).next q
    have e1 : (fun q : Fin c × Bool => crossingPt v (e.symm q.1) q.2) =
        fun q : Fin c × Bool => visitPos (crossParam (cyclicNext κ m) v)
          (bif q.2 then (e.symm q.1).1.1 else (e.symm q.1).1.2)
          (bif !q.2 then (e.symm q.1).1.1 else (e.symm q.1).1.2) :=
      funext fun q => hpt q.1 q.2
    rw [e1] at hn
    exact hn
  · have hl := (h.relabel e).loops_eq
    change loops = _
    rw [hl]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun hi q => ?_, fun hi x b => ?_⟩)
    · have := hi q.1 q.2
      rw [hpt] at this
      exact this
    · have := hi (x, b)
      rw [hpt]
      exact this

end Code

/-! ### Elementary changes of the pattern -/

/-- Labelled moves are relabellings and oriented Reidemeister moves of the diagram codes, so a
labelled chain gives a chain of these through planar codes. -/
theorem LabelledChain.planarChain {Λ : Type*} {I : LabelledCode Λ → Prop} {X Y : LabelledCode Λ}
    (h : LabelledChain I X Y) : ∀ [X.code.Planar] [Y.code.Planar],
      PD.PlanarChain ⟨X.code.toPD, X.code.orientation⟩ ⟨Y.code.toPD, Y.code.orientation⟩ := by
  induction h with
  | rel X Y hXY =>
    intro _ _
    obtain ⟨-, -, hm⟩ := hXY
    cases hm with
    | relabel G hG lab hlab e hG' hlab' =>
      exact PD.PlanarChain.of_isoCarrying G.isPlanar_toPD (G.map e).isPlanar_toPD
        (G.toPD_map_isoCarrying e)
    | kink G₀ hG₀ G hG lab hlab f x u hu hemb hf hlab₀ =>
      exact PD.PlanarChain.of_move G₀.isPlanar_toPD G.isPlanar_toPD
        (Or.inl (GaussCode.isOrientedMove_of_kink hu hemb hf))
    | bigon G₀ hG₀ G hG lab hlab f x y par hs hu hl hemb hf hlab₀ =>
      exact PD.PlanarChain.of_move G₀.isPlanar_toPD G.isPlanar_toPD
        (Or.inl (GaussCode.isOrientedMove_of_bigon hs hu hl hemb hf))
    | @triangle n G hG lab hlab x y z dT dM dB htri hG' hlab' =>
      exact PD.PlanarChain.of_move G.isPlanar_toPD (G.triangleFlip x y z).isPlanar_toPD
        (Or.inl htri.isOrientedMove)
  | refl X =>
    intro _ _
    exact PD.PlanarChain.refl _
  | symm X Y _ ih =>
    intro _ _
    exact ih.symm
  | trans X Z Y _ _ ih ih' =>
    intro _ _
    have := Z.planar
    exact ih.trans ih'

/-- Equal signed Gauss codes may replace each other at the two ends of a chain of relabellings
and oriented Reidemeister moves between diagram codes. -/
theorem GaussCode.planarChain_of_eq {n n' : ℕ} {G₁ G₂ : GaussCode (Fin n)} [G₁.Planar]
    [G₂.Planar] {G₁' G₂' : GaussCode (Fin n')} [G₁'.Planar] [G₂'.Planar] (e : G₁ = G₂)
    (e' : G₁' = G₂')
    (h : PD.PlanarChain ⟨G₁.toPD, G₁.orientation⟩ ⟨G₁'.toPD, G₁'.orientation⟩) :
    PD.PlanarChain ⟨G₂.toPD, G₂.orientation⟩ ⟨G₂'.toPD, G₂'.orientation⟩ := by
  subst e e'
  exact h

/-- The empty property is kept by triangle moves. -/
theorem keptByTriangle_true {Λ : Type*} : KeptByTriangle fun _ : LabelledCode Λ => True :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

variable {κ : Type*} [Finite κ] {m : ℕ} [NeZero m] {v w : κ × ZMod m → EuclideanSpace ℝ (Fin 3)}
  {I : LabelledCode κ → Prop}

/-- **Configurations with the same crossing pattern have the same labelled diagram.** -/
theorem labelledEquivalent_of_agree (hIv : HoldsOnReadOffs I v) (hIw : HoldsOnReadOffs I w)
    (hv : Regular (cyclicNext κ m) v) (hw : Regular (cyclicNext κ m) w)
    (hev : IsEmbedded (cyclicNext κ m) v) (hew : IsEmbedded (cyclicNext κ m) w)
    (hA : (pattern (cyclicNext κ m) v).Agree (pattern (cyclicNext κ m) w)) :
    LabelledEquivalent I v w := by
  obtain ⟨c, pt, sgn, nxt, loops, h, edge, hfst, hP⟩ := hv.exists_patternCode hev
  obtain ⟨c', pt', sgn', nxt', loops', h', edge', hfst', hQ⟩ := hw.exists_patternCode hew
  have := h.planar_of_regular hv
  have := h'.planar_of_regular hw
  obtain ⟨ε, he, hedge⟩ :=
    hP.exists_map_of_agree hQ (hv.isValid_pattern hev) (hw.isValid_pattern hew) hA
  exact labelledEquivalent_of_exists hIv hIw h h' (Relation.EqvGen.rel _ _ ⟨hIv h, hIw h',
    LabelledMove.of_map ε he fun x b => (hfst' _ b).trans ((congrArg Prod.fst (hedge x b)).trans (hfst x b).symm)⟩)

/-- **A crossing that migrates round a corner does not change the labelled diagram.** -/
theorem labelledEquivalent_of_migrate (hIv : HoldsOnReadOffs I v) (hIw : HoldsOnReadOffs I w)
    (hv : Regular (cyclicNext κ m) v) (hw : Regular (cyclicNext κ m) w)
    (hev : IsEmbedded (cyclicNext κ m) v) (hew : IsEmbedded (cyclicNext κ m) w) {a b : κ × ZMod m}
    (hM : (pattern (cyclicNext κ m) v).Migrate (cyclicNext κ m) (pattern (cyclicNext κ m) w) a b) :
    LabelledEquivalent I v w := by
  obtain ⟨c, pt, sgn, nxt, loops, h, edge, hfst, hP⟩ := hv.exists_patternCode hev
  obtain ⟨c', pt', sgn', nxt', loops', h', edge', hfst', hQ⟩ := hw.exists_patternCode hew
  have := h.planar_of_regular hv
  have := h'.planar_of_regular hw
  obtain ⟨ε, he, hedge⟩ :=
    hP.exists_map_of_migrate hQ (hv.isValid_pattern hev) (hw.isValid_pattern hew) hM
  exact labelledEquivalent_of_exists hIv hIw h h' (Relation.EqvGen.rel _ _ ⟨hIv h, hIw h',
    LabelledMove.of_map ε he fun x b => (hfst' _ b).trans ((hedge x b).trans (hfst x b).symm)⟩)

/-- **A triple flip of the crossing pattern is a third Reidemeister move of the labelled
diagram.** -/
theorem labelledEquivalent_of_tripleFlip (hI : KeptByTriangle I) (hIv : HoldsOnReadOffs I v)
    (hIw : HoldsOnReadOffs I w) (hv : Regular (cyclicNext κ m) v)
    (hw : Regular (cyclicNext κ m) w) (hev : IsEmbedded (cyclicNext κ m) v)
    (hew : IsEmbedded (cyclicNext κ m) w) {e f g : κ × ZMod m}
    (hF : (pattern (cyclicNext κ m) v).TripleFlip (pattern (cyclicNext κ m) w) e f g) :
    LabelledEquivalent I v w := by
  obtain ⟨c, pt, sgn, nxt, loops, h, edge, hfst, hP⟩ := hv.exists_patternCode hev
  obtain ⟨c', pt', sgn', nxt', loops', h', edge', hfst', hQ⟩ := hw.exists_patternCode hew
  obtain ⟨x, y, z, dT, dM, dB, htri, ε, he, hedge⟩ := hP.exists_isTriangle_of_tripleFlip hQ
    (hv.isValid_pattern hev) (hw.isValid_pattern hew) hF
  have := h.planar_of_regular hv
  have := h'.planar_of_regular hw
  have hpl := htri.planar_triangleFlip
  let X := h.labelledCode
  have hlab : ∀ q, X.label ((h.toGaussCode.triangleFlip x y z).nxt q) = X.label q :=
    htri.label_triangleFlip X.label_nxt
  let Z : LabelledCode κ := ⟨c, h.toGaussCode.triangleFlip x y z, hpl, X.label, hlab⟩
  have hZ : I Z := hI h.toGaussCode inferInstance X.label X.label_nxt x y z dT dM dB htri hpl hlab
    (hIv h)
  exact labelledEquivalent_of_exists hIv hIw h h' ((LabelledChain.equivalence I).trans (y := Z)
    (Relation.EqvGen.rel _ _ ⟨hIv h, hZ, LabelledMove.triangle h.toGaussCode inferInstance
      X.label X.label_nxt x y z dT dM dB htri hpl hlab⟩)
    (Relation.EqvGen.rel _ _ ⟨hZ, hIw h', LabelledMove.of_map (X := Z) ε he fun a b =>
      (hfst' _ b).trans ((congrArg Prod.fst (hedge a b)).trans (hfst a b).symm)⟩))

/-- **A corner pushed across an edge is a second Reidemeister move of the labelled diagram.** -/
theorem labelledEquivalent_of_poke (hIv : HoldsOnReadOffs I v) (hIw : HoldsOnReadOffs I w)
    (hv : Regular (cyclicNext κ m) v) (hw : Regular (cyclicNext κ m) w)
    (hev : IsEmbedded (cyclicNext κ m) v) (hew : IsEmbedded (cyclicNext κ m) w) {a b : κ × ZMod m}
    (hK : (pattern (cyclicNext κ m) v).Poke (cyclicNext κ m) (pattern (cyclicNext κ m) w) a b) :
    LabelledEquivalent I v w := by
  obtain ⟨c, pt, sgn, nxt, loops, h, edge, hfst, hP⟩ := hv.exists_patternCode hev
  obtain ⟨c', pt', sgn', nxt', loops', h', edge', hfst', hQ⟩ := hw.exists_patternCode hew
  obtain ⟨x, y, f, hb, hf, hr, hedge⟩ := hP.exists_isBigon_of_poke hQ (hv.isValid_pattern hev)
    (hw.isValid_pattern hew) hK
  have := h.planar_of_regular hv
  have := h'.planar_of_regular hw
  obtain ⟨par, hl⟩ := hb.exists_par
  exact labelledEquivalent_of_exists hIv hIw h h' (Relation.EqvGen.rel _ _ ⟨hIv h, hIw h',
    LabelledMove.of_bigon hb.2.1 hb.2.2.1 hl hf hr
      fun q => (hfst' _ _).trans ((congrArg Prod.fst (hedge _ _)).trans (hfst _ _).symm)⟩)

/-- **A fold of an edge across the previous edge is a first Reidemeister move of the labelled
diagram**, preceded by third moves that clear the loop. -/
theorem labelledEquivalent_of_fold (hI : KeptByTriangle I) (hIv : HoldsOnReadOffs I v)
    (hIw : HoldsOnReadOffs I w) (hv : Regular (cyclicNext κ m) v)
    (hw : Regular (cyclicNext κ m) w) (hev : IsEmbedded (cyclicNext κ m) v)
    (hew : IsEmbedded (cyclicNext κ m) w) {g : κ × ZMod m}
    (hF : (pattern (cyclicNext κ m) v).Fold (cyclicNext κ m) (pattern (cyclicNext κ m) w) g) :
    LabelledEquivalent I v w := by
  obtain ⟨c, pt, sgn, nxt, loops, h, edge, hfst, hP⟩ := hv.exists_patternCode hev
  obtain ⟨c', pt', sgn', nxt', loops', h', edge', hfst', hQ⟩ := hw.exists_patternCode hew
  obtain ⟨X, b, l, f, hl, hf, hr, hedge⟩ := hP.exists_isThreadedKink_of_fold hQ
    (hv.isValid_pattern hev) (hw.isValid_pattern hew) hF
  have := h.planar_of_regular hv
  have := h'.planar_of_regular hw
  exact labelledEquivalent_of_exists hIv hIw h h' (LabelledChain.of_threadedKink hI
    (hIv h) (hIw h') hl hf hr fun q =>
      (hfst' _ _).trans ((congrArg Prod.fst (hedge _ _)).trans (hfst _ _).symm))

/-- **A fold of an edge across the next edge is a first Reidemeister move of the labelled
diagram**, preceded by third moves that clear the loop. -/
theorem labelledEquivalent_of_foldBack (hI : KeptByTriangle I) (hIv : HoldsOnReadOffs I v)
    (hIw : HoldsOnReadOffs I w) (hv : Regular (cyclicNext κ m) v)
    (hw : Regular (cyclicNext κ m) w) (hev : IsEmbedded (cyclicNext κ m) v)
    (hew : IsEmbedded (cyclicNext κ m) w) {g : κ × ZMod m}
    (hF : (pattern (cyclicNext κ m) v).FoldBack (cyclicNext κ m) (pattern (cyclicNext κ m) w) g) :
    LabelledEquivalent I v w := by
  obtain ⟨c, pt, sgn, nxt, loops, h, edge, hfst, hP⟩ := hv.exists_patternCode hev
  obtain ⟨c', pt', sgn', nxt', loops', h', edge', hfst', hQ⟩ := hw.exists_patternCode hew
  obtain ⟨X, b, l, f, hl, hf, hr, hedge⟩ := hP.exists_isThreadedKink_of_foldBack hQ
    (hv.isValid_pattern hev) (hw.isValid_pattern hew) hF
  have := h.planar_of_regular hv
  have := h'.planar_of_regular hw
  exact labelledEquivalent_of_exists hIv hIw h h' (LabelledChain.of_threadedKink hI
    (hIv h) (hIw h') hl hf hr fun q =>
      (hfst' _ _).trans ((congrArg Prod.fst (hedge _ _)).trans (hfst _ _).symm))

end Reidemeister
