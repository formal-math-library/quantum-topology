/-
Elements up to sign that the map of a two-handle turned around carries to each other.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SummandParts
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.SignedClasses
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassSides
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.OfficialClasses

/-!
# Elements up to sign at the side of a two-handle turned around

Off the tube the sides of the two diagrams of a two-handle turned around are one side.  Let the
exchanges of the handlebodies read the map of the two-handle over the integers.  When the image of
an element of Floer homology lies in one structure, the element goes to it at this side, up to sign.
Conversely, an element that goes to another one has it as its image, and no part of the image lies
in other structures.

## Main definition

* `RefinedNotions.SignedNaturality.IsReadByExchanges`: maps that are read by exchanges.

## Main results

* `RefinedNotions.SignedNaturality.goesTo_of_isInSummand`: an element and its image.
* `RefinedNotions.SignedNaturality.exists_isInSummand_of_goesTo`: the converse.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface StatementNotions RefinedNotions.OpenBookClass
open FurtherProofs.ContactClass hiding integralGroup
open FarFloer.ContactIndependence
open GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology Polynomial

namespace RefinedNotions.SignedNaturality

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  {Z : BasedCobordism X X₀} {c : X.carrier × unitInterval → Z.bordism.carrier}
  {h : Z.IsTwoHandle T c} {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
  {σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path}
  {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations}
  {m : n₀.diagram.integralHomology o₀ n₀.path .hat univ →ₗ[ℤ[X]]
    n.diagram.integralHomology o n.path .hat univ}
  {M : ModelTheory signedPairs SignedGroup.{0}}
  {G : ∀ {Y : BasedThreeManifold} (s : Y.SpinClass), PlainReading s M}
  {hG : ∀ {Y : BasedThreeManifold} (s : Y.SpinClass), (G s).IsNatural}
  {hof : ∀ {Y : BasedThreeManifold} {s : Y.SpinClass} {n : FloerVertex Y .hat s}
    {o : n.diagram.Orientations}, IsAbsoluteFor s o → Surjective (SignedFloerLimit.of n o)}
  {Rel : ∀ ⦃F : BasedSurface⦄, SignedPair F → SignedPair F → Prop}
  {N : BendHoms M.toBendTheory Rel} {hR : ∀ {F : BasedSurface} {P Q : BodyPair F},
    Rel (.ofBodyPair P) (.ofBodyPair Q) → Q.lower = P.lower}

variable (G N σ m) in
/-- The map `m` of a two-handle turned around is *read by exchanges*: in each pair of handlebodies,
the exchange carries the reading of an element of `k` to that of the one part of its image that is
read in the second pair. -/
def IsReadByExchanges (h₀ : IsAbsoluteFor k o₀) : Prop :=
  ∀ ⦃x₀ : integralGroup n₀ o₀⦄ ⦃a⦄ (_ : IsOpenBookClass.IsInSummand n₀ o₀ x₀ a) ⦃F : BasedSurface⦄
    ⦃d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F⦄ ⦃d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F⦄
    ⦃P Q : SignedPair F⦄ (_ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x)
    (hP : IsUnsignedPair k n₀.diagram d₀ P) (hPQ : Rel P Q) ⦃u : (reversed X).SpinClass⦄,
    IsUnsignedPair u n.diagram d Q →
    ((G k).point h₀ hP x₀ ≫ N.hom hPQ = 0 ∧ ∀ t, IsUnsignedPair t n.diagram d Q →
        summandPart n.diagram o n.path t (m a) = 0) ∨
      ∃ (t : _) (ht : n.diagram.IsAdmissibleFor .hat t) (h : IsAbsoluteFor t o)
        (hQ : IsUnsignedPair t n.diagram d Q), (G k).point h₀ hP x₀ ≫ N.hom hPQ =
          (G t).point (n := withClass n ht) h hQ (summandPart n.diagram o n.path t (m a)) ∧
        ∀ t' ≠ t, IsUnsignedPair t' n.diagram d Q → summandPart n.diagram o n.path t' (m a) = 0

variable {E : DualTube X X₀ T} {W : BasedSide X}
  (hE : ∀ y, E.toBase y ∉ T.closedTube → Z.bordism.outEnd y = c (E.toBase y, 1))
include hE

/-- **The image of an element** in one structure: the element goes to it at the side of the
two-handle. -/
theorem goesTo_of_isInSummand (hH : (signedClasses G hG hof N hR).HasStructures)
    {h₀ : IsAbsoluteFor k o₀} (hm : IsReadByExchanges σ m G N h₀) (hW : n.side = turnedSide W)
    {x₀ : integralGroup n₀ o₀} {a} (ha : IsOpenBookClass.IsInSummand n₀ o₀ x₀ a)
    {x : integralGroup n o} (hx : IsOpenBookClass.IsInSummand n o x (m a)) :
    (signedClasses G hG hof N hR).GoesTo E W (SignedFloerLimit.of n₀ o₀ x₀)
      (SignedFloerLimit.of n o x) := by
  have hx' := summandPart_eq hx
  have h0 : x₀ = 0 → x = 0 := fun h => by
    subst h
    obtain ⟨ι, -, rfl⟩ := ha
    rw [← hx', map_zero, map_zero, map_zero]
  refine ⟨fun h => ?_, fun {F i₀ i} hi {W₀} hW₀ {P Q} hPQ hWi hQ {z₀} hz₀ => ?_⟩
  · rw [h0 (eq_zero_of_signedFloerLimit (hG k) (pos_of_turnedTwoHandle σ) h₀ h)]
    exact signedFloerLimit_of_zero n o
  have hn₀ : n₀.side = W₀ := BasedSide.ext (by
    rw [carrier_side_eq_preimage σ E hE, hW, hW₀]
    rfl)
  let H := signedClasses G hG hof N hR
  by_cases hx₀ : x₀ = 0
  · have e1 : H.map hPQ z₀ = 0 := by
      rw [(H.eq_zero_iff hz₀).2 ((congrArg _ hx₀).trans (signedFloerLimit_of_zero n₀ o₀)),
        H.map_zero]
    exact ⟨fun z hz => e1.trans ((H.eq_zero_iff hz).2 ((congrArg _ (h0 hx₀)).trans
      (signedFloerLimit_of_zero n o))).symm, fun _ => e1⟩
  obtain ⟨d₀, hd₀⟩ := hz₀.exists_chart hn₀
  have hP := hz₀.isDiagramPair (nonempty_of_ne_zero hx₀) hn₀ hd₀
  have e₀ : (G k).point h₀ (P := .ofBodyPair P) ⟨hP, rfl⟩ x₀ = z₀ :=
    H.unique ⟨n₀, o₀, h₀, d₀, hP, x₀, hn₀, hd₀, rfl, rfl⟩ hz₀
  obtain ⟨d, hσ, hd⟩ := exists_isReadOn_turned σ hP.isReadOn
  have hi' : ∀ y, i (d y) = n.diagram.inclusion y := fun y => by
    obtain ⟨y, rfl⟩ := σ.surfaceEquiv.1.surjective y
    rw [hσ, ← hi, hd₀]
    exact toBase_inclusion E hE σ y
  have hadm := isAdmissible_turned σ
  have hU : W.carrierᶜ = n.diagram.upperBody := by
    rw [← compl_side, hW]
    rfl
  have hup : Q.upper.IsReadBy d n.diagram.upper := by
    have h1 : ∀ y, i y ∈ n.diagram.upperBody := fun y => hU.le (hWi y)
    rw [hQ, dyingLoops_congr hU hWi h1]
    exact isReadBy_upper (X := reversed X) (D := n.diagram) (i := i) (pos_of_turnedTwoHandle' σ)
      hd.map_point hi' h1
  obtain ⟨u, -, hu⟩ | h1 := hH hadm.2 hd (H.lower_eq hPQ ▸ isReadBy_turned σ hσ hP.lower) hup
  swap
  · exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  -- a value of the second element belongs to its part, unless it is zero
  have key : ∀ z, H.IsReading (turnedSide W) i Q (SignedFloerLimit.of n o x) z →
      (IsUnsignedPair s n.diagram d (.ofBodyPair Q) → x = 0) → z = 0 := fun z hz h1 => by
    by_contra hne
    have h2 : x ≠ 0 := fun h2 => hne ((H.eq_zero_iff hz).2 ((congrArg _ h2).trans
      (signedFloerLimit_of_zero n o)))
    exact h2 (h1 ⟨hz.isDiagramPair (nonempty_of_ne_zero h2) hW hi', rfl⟩)
  obtain ⟨e, hz'⟩ | ⟨t, ht, h, hQ', e, hz'⟩ := hm ha hσ ⟨hP, rfl⟩ hPQ ⟨hu, rfl⟩
  · rw [e₀] at e
    exact ⟨fun z hz => e.trans (key z hz fun h => hx'.symm.trans (hz' s h)).symm, fun _ => e⟩
  rw [e₀] at e
  obtain rfl | hst := eq_or_ne t s
  · rw [hx'] at e
    have hz : H.IsReading (turnedSide W) i Q (SignedFloerLimit.of n o x) _ :=
      ⟨n, o, h, d, hQ'.toIsDiagramPair, x, hW, hi', rfl, rfl⟩
    exact ⟨fun z hz' => e.trans (H.unique hz hz'), fun h' => (h' _ hz).elim⟩
  · rw [summandPart_eq_zero hst.symm hx] at e
    have e' := e.trans ((eq_whisker SignedGroup.point_zero _).trans Limits.zero_comp)
    exact ⟨fun z hz => e'.trans (key z hz fun h => hx'.symm.trans (hz' s hst.symm h)).symm,
      fun _ => e'⟩

/-- **Elements that go to each other** at the side of a two-handle turned around are an element and
its image, and the image has no parts in other structures. -/
theorem exists_isInSummand_of_goesTo
    (hapart : ∀ {Y : BasedThreeManifold} {s t : Y.SpinClass} {n : FloerVertex Y .hat s}
      {ht : n.diagram.IsAdmissibleFor .hat t} {o o' : n.diagram.Orientations}
      (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor t o') {F : BasedSurface}
      {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : SignedPair F}
      (h : IsUnsignedPair s n.diagram d P) (h' : IsUnsignedPair t n.diagram d P) (_ : s ≠ t)
      {x : integralGroup n o} {y : integralGroup (withClass n ht) o'},
      (G s).point ho h x = (G t).point (n := withClass n ht) ho' h' y → x = 0)
    (hT : ∀ {hk : ∀ n : FloerVertex (reversed X₀) .hat k, (n.diagram.spinGenerators k).Nonempty}
      {t : (reversed X).SpinClass}
      {ht : ∀ n : FloerVertex (reversed X) .hat t, (n.diagram.spinGenerators t).Nonempty}
      {i₀ : Σ n : FloerVertex (reversed X₀) .hat k, VertexReading n}
      {i : Σ n : FloerVertex (reversed X) .hat t, VertexReading n}
      {g : Diffeo i₀.2.surface i.2.surface}, i.1.side = turnedSide W → IsCarriedSide (i₀ := i₀)
        (i := i) (vertexSteps (pairReading .hat k) hk) (vertexSteps (pairReading .hat t) ht)
          E.toBase (@IsUpperExchange) g →
      Rel (.ofBodyPair (BodyPair.move g i₀.2.pair)) (.ofBodyPair i.2.pair))
    {h₀ : IsAbsoluteFor k o₀} (hm : IsReadByExchanges σ m G N h₀) (hW : n.side = turnedSide W)
    (ho : IsAbsoluteFor s o) {x₀ : integralGroup n₀ o₀} {a}
    (ha : IsOpenBookClass.IsInSummand n₀ o₀ x₀ a) {b : SignedFloerLimit (reversed X) s}
    (hb : (signedClasses G hG hof N hR).GoesTo E W (SignedFloerLimit.of n₀ o₀ x₀) b) :
    ∃ x : integralGroup n o, IsOpenBookClass.IsInSummand n o x (m a) ∧
      SignedFloerLimit.of n o x = b := by
  let H := signedClasses G hG hof N hR
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction T
  have he : ∀ x, levelFn T x = 0 → (fun y => -q y) =ᶠ[𝓝 x] fun y => 1 - levelFn T y := fun x hx =>
    (hq0 x hx).mono fun y hy => (congrArg (-·) hy).trans (neg_sub _ _)
  have hB := isBelow_turned σ hW hq hq0 hqT
  have hadm := isAdmissibleFor_hat (isAdmissible_turned σ).2
  obtain ⟨y, rfl⟩ := hof ho b
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    obtain ⟨ι, -, rfl⟩ := ha
    rw [map_zero, map_zero]
    obtain ⟨ι', hι'⟩ := exists_hasCoefficients_inclusion o n.path s
    exact ⟨0, ⟨ι', hι', map_zero ι'⟩, (signedFloerLimit_of_zero n o).trans
      (hb.eq_zero (signedFloerLimit_of_zero n₀ o₀)).symm⟩
  have hk := nonempty_of_ne_zero hx₀
  have hn₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier := by
    rw [carrier_side_eq_preimage σ E hE, hW]
    rfl
  obtain ⟨u⟩ := nonempty_vertexReading (pos_of_turnedTwoHandle σ) (hk n₀)
  -- the exchange in the pair of any structure
  have key : ∀ t, (∀ m : FloerVertex (reversed X) .hat t, (m.diagram.spinGenerators t).Nonempty) →
      (t ≠ s → summandPart n.diagram o n.path t (m a) = 0) ∧ (t = s →
        SignedFloerLimit.of n o (summandPart n.diagram o n.path s (m a)) =
          SignedFloerLimit.of n o y) := fun t ht => by
    obtain ⟨v⟩ := nonempty_vertexReading (n := withClass n (hadm t)) (pos_of_turnedTwoHandle' σ)
      (ht _)
    obtain ⟨g, hg⟩ := exists_isCarriedSide E he h.2.1 (pairReading .hat k) (pairReading .hat t)
      (hne₀ := hk) (hne := ht) u v hB hn₀ hW
    let i₀ : C(v.surface, X₀.carrier) :=
      ⟨fun y => u.incl (g.symm y), u.incl.continuous.comp g.toDiffeomorph.symm.continuous⟩
    have hgi : ∀ y, v.incl (g y) = E.toBase (u.incl y) := hg.incl_apply
    have hi : ∀ y, E.toBase (i₀ y) = v.incl y := fun y =>
      (hgi _).symm.trans (congrArg v.incl (g.toDiffeomorph.apply_symm_apply y))
    have hP := u.isDiagramPair.map g
    have hσ : ∀ y, v.chart (σ.surfaceEquiv.1 y) = (u.chart.trans g.toDiffeomorph) y := fun y =>
      v.isSmoothEmbedding_incl.isEmbedding.injective (((v.incl_chart _).trans
        ((toBase_inclusion E hE σ y).symm.trans (congrArg E.toBase (u.incl_chart y).symm))).trans
          (hgi _).symm)
    have hd₀ : ∀ y, i₀ ((u.chart.trans g.toDiffeomorph) y) = n₀.diagram.inclusion y := fun y =>
      (congrArg u.incl (g.toDiffeomorph.symm_apply_apply _)).trans (u.incl_chart y)
    have hPQ := hT (i₀ := ⟨n₀, u⟩) (i := ⟨withClass n (hadm t), v⟩) hW hg
    have hU : n.side.carrierᶜ = W.carrierᶜ := by
      rw [hW]
      rfl
    have hn : ∀ y, v.incl y ∈ n.side.carrierᶜ := fun y => (compl_side n).ge
      (n.diagram.isDiagram.complexStructure.range_eq.subset (mem_range_self (v.chart.symm y))).2
    have hGo := hb.map_eq hi hn₀ hPQ (fun y => hU.le (hn y))
      ((v.upper_pair hn).trans (dyingLoops_congr hU _ _))
        ⟨n₀, o₀, h₀, _, hP, x₀, rfl, hd₀, rfl, rfl⟩
    have hQ : IsUnsignedPair t n.diagram v.chart (.ofBodyPair v.pair) := ⟨v.isDiagramPair, rfl⟩
    have h1 (h' : IsUnsignedPair s n.diagram v.chart (.ofBodyPair v.pair)) :=
      hGo.1 _ ⟨n, o, ho, v.chart, h'.toIsDiagramPair, y, hW, v.incl_chart, rfl, rfl⟩
    obtain ⟨e, hz⟩ | ⟨t', ht', h', hQ', e, hz⟩ := hm ha hσ ⟨hP, rfl⟩ hPQ hQ
    · refine ⟨fun _ => hz t hQ, ?_⟩
      rintro rfl
      rw [hz t hQ, (PlainReading.point_eq_zero_iff (h := hQ)).1 ((h1 hQ).symm.trans e)]
    refine ⟨fun hts => ?_, ?_⟩
    · obtain rfl | htt := eq_or_ne t t'
      swap
      · exact hz t htt hQ
      by_cases hs : IsUnsignedPair s n.diagram v.chart (.ofBodyPair v.pair)
      · exact hapart (n := withClass n ht') (ht := n.isAdmissible) h' ho hQ' hs hts
          (e.symm.trans (h1 hs))
      refine (PlainReading.point_eq_zero_iff (n := withClass n ht') (h := hQ')).1 (e.symm.trans ?_)
      by_cases hz : ∃ z, H.IsReading (turnedSide W) v.incl v.pair (SignedFloerLimit.of n o y) z
      swap
      · exact hGo.2 (not_exists.1 hz)
      obtain ⟨z, hz⟩ := hz
      refine (hGo.1 z hz).trans (by_contra fun h0 => ?_)
      have hy : y ≠ 0 := fun hy => h0 ((H.eq_zero_iff hz).2 (hy ▸ signedFloerLimit_of_zero n o))
      exact hs ⟨hz.isDiagramPair (nonempty_of_ne_zero hy) hW v.incl_chart, rfl⟩
    · rintro rfl
      obtain rfl | htt := eq_or_ne t t'
      · obtain h2 | h2 := PlainReading.point_eq_iff.1 ((h1 hQ).symm.trans e)
        · rw [h2]
        · rw [h2, signedFloerLimit_of_neg]
      · rw [hz t htt hQ, hapart (ht := ht') ho h' hQ hQ' htt ((h1 hQ).symm.trans e)]
  have hz : ∀ t, (¬∀ m : FloerVertex (reversed X) .hat t, (m.diagram.spinGenerators t).Nonempty) →
      ∀ x : integralGroup (withClass n (hadm t)) o, x = 0 := fun t ht x =>
    by_contra fun hx => ht (nonempty_of_ne_zero hx)
  refine ⟨_, isInSummand_summandPart fun t hts => ?_, ?_⟩
  · by_cases ht : ∀ m : FloerVertex (reversed X) .hat t, (m.diagram.spinGenerators t).Nonempty
    exacts [(key t ht).1 hts, hz t ht _]
  · by_cases hs : ∀ m : FloerVertex (reversed X) .hat s, (m.diagram.spinGenerators s).Nonempty
    exacts [(key s hs).2 rfl, congrArg _ ((hz s hs _).trans (hz s hs y).symm)]

end RefinedNotions.SignedNaturality

end
