/-
Elements up to sign that go to one another under a surgery, along chains of sides.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.SignedChains
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.SignedClasses
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassSides

/-!
# Elements up to sign along chains of sides

Exchanges of handlebodies with natural morphisms carry the same elements up to sign to each other at
both ends of a chain of steps off the tube of a surgery.  So elements that go to one another at one
side do so at the other one.

## Main results

* `RefinedNotions.SignedNaturality.carries_of_eqvGen`: exchanges at the ends of a chain of sides.
* `RefinedNotions.SignedNaturality.goesTo_of_eqvGen`: elements that go to one another.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface StatementNotions
open FurtherProofs.ContactClass hiding integralGroup
open GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology

namespace RefinedNotions.SignedNaturality

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  {k : (reversed X₀).SpinClass} {s t : (reversed X).SpinClass} {E : DualTube X X₀ T}
  {M : ModelTheory signedPairs SignedGroup.{0}}
  {G : ∀ {Y : BasedThreeManifold} (s : Y.SpinClass), PlainReading s M}
  {hG : ∀ {Y : BasedThreeManifold} (s : Y.SpinClass), (G s).IsNatural}
  {hof : ∀ {Y : BasedThreeManifold} {s : Y.SpinClass} {n : FloerVertex Y .hat s}
    {o : n.diagram.Orientations}, IsAbsoluteFor s o → Surjective (SignedFloerLimit.of n o)}
  {Rel : ∀ ⦃F : BasedSurface⦄, SignedPair F → SignedPair F → Prop}
  {N : BendHoms M.toBendTheory Rel} {hR : ∀ {F : BasedSurface} {P Q : BodyPair F},
    Rel (.ofBodyPair P) (.ofBodyPair Q) → Q.lower = P.lower}

/-- The map of a side of both manifolds at an element, by the map of the pairs on one surface. -/
theorem point_comp_carriedHom {hk : ∀ n : FloerVertex (reversed X₀) .hat k,
      (n.diagram.spinGenerators k).Nonempty} {hs : ∀ n : FloerVertex (reversed X) .hat s,
      (n.diagram.spinGenerators s).Nonempty} {p : X₀.carrier ≃ X.carrier} {G₀ : PlainReading k M}
    {i₀ : Σ n : FloerVertex (reversed X₀) .hat k, VertexReading n}
    {i : Σ n : FloerVertex (reversed X) .hat s, VertexReading n}
    {g : Diffeo i₀.2.surface i.2.surface} {o₀ : i₀.1.diagram.Orientations}
    (hg : IsCarriedSide (i₀ := i₀) (i := i) (pairSteps M hk) (pairSteps M hs) p Rel g)
    {ho : IsAbsoluteFor k o₀} {P : SignedPair i.2.surface}
    (hP : (SignedPair.ofBodyPair i₀.2.pair).move g = P) (hPQ : Rel P (.ofBodyPair i.2.pair))
    {d : i₀.1.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ i.2.surface}
    (hd : ∀ x, d x = g (i₀.2.chart x))
    (h : IsUnsignedPair k i₀.1.diagram i₀.2.chart (.ofBodyPair i₀.2.pair))
    (h' : IsUnsignedPair k i₀.1.diagram d P) (x : integralGroup i₀.1 o₀) :
    G₀.point ho h x ≫ hg.hom N = G₀.point ho h' x ≫ N.hom hPQ := by
  subst hP
  obtain rfl : i₀.2.chart.trans g.toDiffeomorph = d := Diffeomorph.ext fun x => (hd x).symm
  have h1 := G₀.homAll_map ho g h rfl h'
  have h2 := (Category.assoc (G₀.homAll ho h) (M.toBendTheory.map g rfl).hom
    (N.hom hg.rel)).symm.trans (eq_whisker h1 (N.hom hg.rel))
  exact (Category.assoc (SignedGroup.point x) (G₀.homAll ho h) _).trans
    ((whisker_eq (SignedGroup.point x) h2).trans (Category.assoc _ _ _).symm)

variable {f : X.carrier → ℝ} {W W' : BasedSide X}

/-- **Chains of steps** carry the values of the exchanges along. -/
theorem carries_of_eqvGen
    (hf : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hw : X.basepoint ∉ T.closedTube)
    (hpos : (∀ n : FloerVertex (reversed X₀) .hat k, 0 < n.diagram.genus) ∨
      ∀ n : FloerVertex (reversed X) .hat t, 0 < n.diagram.genus)
    (hk : ∀ n : FloerVertex (reversed X₀) .hat k, (n.diagram.spinGenerators k).Nonempty)
    (ht : ∀ n : FloerVertex (reversed X) .hat t, (n.diagram.spinGenerators t).Nonempty)
    (hT : ∀ {W : BasedSide X} {i₀ : Σ n : FloerVertex (reversed X₀) .hat k, VertexReading n}
      {i : Σ n : FloerVertex (reversed X) .hat t, VertexReading n}
      {g : Diffeo i₀.2.surface i.2.surface}, W.IsBelow f T.closedTube →
        i.1.side = turnedSide W → IsCarriedSide (i₀ := i₀) (i := i)
          (vertexSteps (pairReading .hat k) hk) (vertexSteps (pairReading .hat t) ht) E.toBase
            (@IsUpperExchange) g →
      Rel (.ofBodyPair (BodyPair.move g i₀.2.pair)) (.ofBodyPair i.2.pair))
    (hWW : Relation.EqvGen (IsTubeStep f T) W W') (hW : W.IsBelow f T.closedTube)
    {a : SignedFloerLimit (reversed X₀) k} {c : SignedFloerLimit (reversed X) t}
    (H : (signedClasses G hG hof N hR).Carries E W a c) :
    (signedClasses G hG hof N hR).Carries E W' a c := by
  rintro F i₀ i hi W₀ hW₀ P Q h _ _ ⟨n₀, o₀, ho₀, d₀, hd₀, x, hn₀, hi₀, hx, rfl⟩
    ⟨n, o, ho, d, hd, y, hn, hid, hy, rfl⟩
  have hn₀ : n₀.side.carrier = E.toBase ⁻¹' W'.carrier := hn₀ ▸ hW₀
  obtain ⟨U₀, hU₀⟩ := DualTube.exists_side E hf hw hW
  let m₀ := vertexOver .hat k (turnedSide U₀)
  have hm₀ : m₀.side.carrier = E.toBase ⁻¹' W.carrier :=
    (congrArg BasedSide.carrier (side_vertexOver _)).trans hU₀
  let m := vertexOver .hat t (turnedSide W)
  have hmW : m.side = turnedSide W := side_vertexOver _
  have hg := genus_eq_of_isBelow E hw hW hm₀ hmW
  obtain ⟨u⟩ := nonempty_vertexReading (hpos.elim (· _) fun h => hg ▸ h m) (hk _)
  obtain ⟨v⟩ := nonempty_vertexReading (hpos.elim (fun h => hg ▸ h _) (· m)) (ht _)
  obtain ⟨g, hU⟩ := exists_isCarriedSide (hne₀ := hk) (hne := ht) E hf hw (pairReading .hat k)
    (pairReading .hat t) u v hW hm₀ hmW
  let j₀ : Σ n : FloerVertex (reversed X₀) .hat k, VertexReading n := ⟨m₀, u⟩
  let j : Σ n : FloerVertex (reversed X) .hat t, VertexReading n := ⟨m, v⟩
  let i₁ : Σ n : FloerVertex (reversed X₀) .hat k, VertexReading n := ⟨n₀, F, d₀, P, hd₀⟩
  let j₁ : Σ n : FloerVertex (reversed X) .hat t, VertexReading n := ⟨n, F, d, Q, hd⟩
  have hi₁ : ∀ z, i₁.2.incl z = i₀ z := fun z =>
    (hi₀ _).symm.trans (congrArg i₀ (d₀.apply_symm_apply z))
  have hj₁ : ∀ z, j₁.2.incl z = i z := fun z =>
    (hid _).symm.trans (congrArg i (d.apply_symm_apply z))
  have hP : (SignedPair.ofBodyPair P).move (.refl F) = .ofBodyPair P := SignedPair.move_refl _
  have hU' : IsCarriedSide (i₀ := j₀) (i := j) (pairSteps M hk) (pairSteps M ht) E.toBase Rel g :=
    isCarriedSide_pairSteps (i₀ := j₀) (i := j) hU (hT (i₀ := j₀) (i := j) hW hmW hU)
  have hV : IsCarriedSide (i₀ := i₁) (i := j₁) (pairSteps M hk) (pairSteps M ht) E.toBase Rel
      (.refl F) :=
    ⟨hn₀.trans (congrArg (fun V => E.toBase ⁻¹' V.carrier) hn.symm),
      fun z => (hj₁ z).trans ((hi z).symm.trans (congrArg _ (hi₁ z).symm)),
      (congrArg (Rel · (.ofBodyPair Q)) hP).mpr h⟩
  have ho₁ := isAbsoluteFor_absoluteSystem (D := m₀.diagram) k
  obtain ⟨x', hx'⟩ := hof (n := m₀) ho₁ a
  have ho₂ := isAbsoluteFor_absoluteSystem (D := m.diagram) t
  obtain ⟨y', hy'⟩ := hof (n := m) ho₂ c
  refine (point_comp_carriedHom (i₀ := i₁) (i := j₁) hV hP h (fun _ => rfl) ⟨hd₀, rfl⟩ ⟨hd₀, rfl⟩
    x).symm.trans (point_eq_of_eqvGen (i₀ := j₀) (j₀ := i₁) (i := j) (j := j₁) hf hw hpos hT hWW
      hmW hn (hG k) (hG t) (hU := hU') (ho₀ := ho₁) (ho := ho₂) (hx'.trans hx.symm)
        (hy'.trans hy.symm) ?_)
  have hd := u.isDiagramPair.map g
  refine (point_comp_carriedHom (i₀ := j₀) (i := j) hU' (SignedPair.move_ofBodyPair g u.pair)
    (hT (i₀ := j₀) (i := j) hW hmW hU) (fun _ => rfl) ⟨u.isDiagramPair, rfl⟩ ⟨hd, rfl⟩ x').trans
    (H (i₀ := u.incl.comp ⟨g.symm, g.symm.toDiffeomorph.continuous⟩) (fun x => ?_) hm₀
      (hT (i₀ := j₀) (i := j) hW hmW hU)
      ⟨m₀, _, ho₁, _, hd, x', rfl, fun y => ?_, hx', rfl⟩
        ⟨m, _, ho₂, _, v.isDiagramPair, y', hmW, v.incl_chart, hy', rfl⟩)
  · exact (hU.incl_apply _).symm.trans (congrArg v.incl (g.toDiffeomorph.apply_symm_apply x))
  · exact (congrArg u.incl (g.toDiffeomorph.symm_apply_apply _)).trans (u.incl_chart y)

/-- **Elements that go to one another** at a side below the tube do so at all sides to which it is
joined off the tube. -/
theorem goesTo_of_eqvGen (hH : (signedClasses G hG hof N hR).HasStructures)
    (hf : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hw : X.basepoint ∉ T.closedTube)
    (hpos : (∀ n : FloerVertex (reversed X₀) .hat k, 0 < n.diagram.genus) ∨
      ∀ t, ∀ n : FloerVertex (reversed X) .hat t, 0 < n.diagram.genus)
    (hT : ∀ {hk : ∀ n : FloerVertex (reversed X₀) .hat k, (n.diagram.spinGenerators k).Nonempty}
      {t : (reversed X).SpinClass}
      {ht : ∀ n : FloerVertex (reversed X) .hat t, (n.diagram.spinGenerators t).Nonempty}
      {W : BasedSide X} {i₀ : Σ n : FloerVertex (reversed X₀) .hat k, VertexReading n}
      {i : Σ n : FloerVertex (reversed X) .hat t, VertexReading n}
      {g : Diffeo i₀.2.surface i.2.surface}, W.IsBelow f T.closedTube →
        i.1.side = turnedSide W → IsCarriedSide (i₀ := i₀) (i := i)
          (vertexSteps (pairReading .hat k) hk) (vertexSteps (pairReading .hat t) ht) E.toBase
            (@IsUpperExchange) g →
      Rel (.ofBodyPair (BodyPair.move g i₀.2.pair)) (.ofBodyPair i.2.pair))
    (hWW : Relation.EqvGen (IsTubeStep f T) W W') (hW : W.IsBelow f T.closedTube)
    (hW' : W'.IsBelow f T.closedTube) {a : SignedFloerLimit (reversed X₀) k}
    {b : SignedFloerLimit (reversed X) s} (H : (signedClasses G hG hof N hR).GoesTo E W a b) :
    (signedClasses G hG hof N hR).GoesTo E W' a b :=
  H.of_carries hH hw hW' fun hk t ht _ =>
    carries_of_eqvGen hf hw (hpos.imp_right (· t)) hk ht (hT (hk := hk) (ht := ht)) hWW hW

end RefinedNotions.SignedNaturality

end
